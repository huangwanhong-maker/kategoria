// Records held to an ontology, and a record read as a set-valued functor on the order of kinds (docs/theory.md §9, Definition 9.7).
//
// A record holds members (each with an identifier, a kind, a text and values on axes) and links between them (each naming a
// relation). problems() names every way a record fails its ontology; fits() answers the same as a verdict. copresheaf()
// reads a record as the functor X : Kinds -> FinSet that sends a kind k to the members of kinds beneath it (k itself
// included), and an arrow k <= l to the inclusion; carrying a record along a revision is the left Kan extension of this
// functor (revision.hpp, Proposition 9.10).
#pragma once

#include <kategoria/ontologies/admission.hpp>
#include <kategoria/sets/copresheaf.hpp>

#include <algorithm>
#include <map>
#include <string>
#include <vector>

namespace kategoria::ontologies {

// A member of a kind. kybernesis's ontology of facts calls its members facts.
struct Fact {
  std::string id, kind, text;
  std::map<std::string, std::string> axes;
  bool operator==(const Fact&) const = default;
};

struct Link {
  std::string relation, from, to;
  bool operator==(const Link&) const = default;
};

struct Record {
  std::vector<Fact> facts;
  std::vector<Link> links;
};

struct Problem {
  std::string where, what;
};

// Every way a record fails its ontology, each named: an id missing or given twice, an unknown kind, an axis that is none or
// does not apply or has no such value, a required axis missing, a link whose relation or ends do not fit.
inline std::vector<Problem> problems(const Ontology& o, const Record& r) {
  std::vector<Problem> out;
  std::map<std::string, const Fact*> by_id;
  for (const auto& f : r.facts) {
    if (f.id.empty()) out.push_back({"a fact", "it has no id"});
    else if (by_id.count(f.id)) out.push_back({"fact " + f.id, "its id is given twice"});
    by_id[f.id] = &f;
    if (!o.kind(f.kind)) {
      out.push_back({"fact " + f.id, "its kind " + f.kind + " is not in the ontology"});
      continue;
    }
    for (const auto& [axis, value] : f.axes) {
      const Axis* a = o.axis(axis);
      if (!a) out.push_back({"fact " + f.id, "it is described on " + axis + ", which is no axis of the ontology"});
      else if (!o.applies(*a, f.kind)) out.push_back({"fact " + f.id, axis + " does not apply to " + f.kind});
      else if (std::find(a->values.begin(), a->values.end(), value) == a->values.end()) out.push_back({"fact " + f.id, value + " is no value of " + axis});
    }
    for (const auto& a : o.axes)
      if (o.required(a, f.kind) && !f.axes.count(a.name)) out.push_back({"fact " + f.id, a.name + " is required for " + f.kind + " and not given"});
  }
  for (const auto& l : r.links) {
    const std::string where = "link " + l.from + " " + l.relation + " " + l.to;
    const Relation* rel = o.relation(l.relation);
    if (!rel) {
      out.push_back({where, l.relation + " is no relation of the ontology"});
      continue;
    }
    const auto a = by_id.find(l.from), b = by_id.find(l.to);
    if (a == by_id.end() || b == by_id.end()) {
      out.push_back({where, "it joins a fact the record does not hold"});
      continue;
    }
    if (!o.beneath(a->second->kind, rel->from)) out.push_back({where, a->second->kind + " is not a kind of " + rel->from + ", where " + l.relation + " begins"});
    if (!o.beneath(b->second->kind, rel->to)) out.push_back({where, b->second->kind + " is not a kind of " + rel->to + ", where " + l.relation + " ends"});
  }
  return out;
}

// Whether a record fits its ontology, as a verdict: every problem is a piece of evidence.
inline Verdict fits(const Ontology& o, const Record& r) {
  const std::string claim = "the record fits the ontology " + o.name + " (version " + std::to_string(o.version) + ")";
  const auto ps = problems(o, r);
  const std::size_t examined = r.facts.size() + r.links.size();
  if (ps.empty()) return Verdict::yes(claim, kernel::count(r.facts.size(), "fact") + " and " + kernel::count(r.links.size(), "link") + ": every kind, value, required axis and link fits", examined);
  Verdict v = Verdict::no(claim, ps.front().where + ": " + ps.front().what + (ps.size() > 1 ? ", and " + kernel::count(ps.size() - 1, "other problem") : std::string()), examined);
  for (const auto& p : ps) v.with("at", p.where + ": " + p.what);
  return v;
}

// Where a value stands on an ordered axis (0 lowest), or -1.
inline long rank(const Axis& a, const std::string& value) {
  for (std::size_t i = 0; i < a.values.size(); i++)
    if (a.values[i] == value) return static_cast<long>(i);
  return -1;
}

// A record as a set-valued functor on the order of kinds K (kinds_category(o)): X(k) holds the ids of the facts whose kind is
// k or beneath it, in the record's order, and X(k <= l) is the inclusion. Facts of kinds the ontology lacks are left out.
inline sets::Copresheaf copresheaf(const Ontology& o, const Category& K, const Record& r, std::string name = "X") {
  sets::Copresheaf X{std::move(name), std::vector<std::vector<std::string>>(K.objects.size()), std::vector<sets::Function>(K.size())};
  for (Index c = 0; c < K.objects.size(); c++)
    for (const auto& f : r.facts)
      if (o.kind(f.kind) && o.beneath(f.kind, K.objects[c])) X.elements[c].push_back(f.id);
  for (Index g = 0; g < K.size(); g++)
    for (const auto& id : X.elements[K.dom(g)]) {
      const auto& to = X.elements[K.cod(g)];
      const auto at = std::find(to.begin(), to.end(), id);
      X.action[g].push_back(at == to.end() ? none : static_cast<Index>(at - to.begin()));
    }
  return X;
}

}  // namespace kategoria::ontologies
