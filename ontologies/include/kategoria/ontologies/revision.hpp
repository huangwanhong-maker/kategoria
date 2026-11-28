// Revisions of an ontology: a mapping from one version to a later one, admitted when it is lawful, and records carried along
// it with what does not survive said by name (docs/theory.md §9, Definition 9.8).
//
// A revision (O, O', m) is admitted when both ontologies are and:
//
//   the mapping is between the two versions (one name, a later version);
//   every kind has an image, which keeps its register (rho' after m equals rho);
//   every value of an axis kept has an image;
//   every relation has an image whose ends contain the images of its own, or is dropped;
//   when fixed kinds are given: each is sent to itself, and every kind keeps the fixed kind it reduces to (the least fixed
//   kind at or above it);
//   and, decided by kategoria, the map of values of each ordered axis kept is a functor of their chains, and the map of kinds
//   is a functor of their orders (extend, verified by functors::verify).
//
// A record is carried by relabelling: kinds and values mapped, a value on an axis the revision does not keep for the new kind
// dropped and said, a link whose relation is dropped said. Read as set-valued functors, the carried record is the left Kan
// extension of the record along the map of kinds (Proposition 9.10), which carried_as_extension decides against kategoria's
// own sets::left_kan. Of a record that fits, what the carried record then lacks is only what the revision newly requires
// (Proposition 9.11).
#pragma once

#include <kategoria/ontologies/records.hpp>

#include <algorithm>
#include <string>
#include <vector>

namespace kategoria::ontologies {

inline std::string image_kind(const Mapping& m, const std::string& k) {
  const auto it = m.kinds.find(k);
  return it == m.kinds.end() ? k : it->second;
}

inline std::string image_value(const Mapping& m, const std::string& axis, const std::string& v) {
  const auto a = m.values.find(axis);
  if (a == m.values.end()) return v;
  const auto it = a->second.find(v);
  return it == a->second.end() ? v : it->second;
}

// The image of a relation, or empty when it is dropped.
inline std::string image_relation(const Mapping& m, const std::string& r) {
  if (m.dropped.count(r)) return {};
  const auto it = m.relations.find(r);
  return it == m.relations.end() ? r : it->second;
}

// What is asked of a revision beyond its lawfulness.
struct Conditions {
  Requirements requirements;       // asked of both ontologies
  std::vector<std::string> fixed;  // kinds the revision sends to themselves; every kind keeps the fixed kind it reduces to
};

inline constexpr const char* kinds_functor = "the map of kinds is a functor of their orders";
inline constexpr const char* order_kept = "every ordered axis kept keeps its order: its map of values is a functor of their chains";

// The map of kinds as a functor between the orders of kinds, when it is one; the categories are named after the versions.
struct KindsMap {
  Category from, to;
  Extension extension;
};

inline KindsMap kinds_map(const Ontology& from, const Ontology& to, const Mapping& m, std::size_t most = 5000) {
  KindsMap r{kinds_category(from, most, "Kinds " + std::to_string(from.version)), kinds_category(to, most, "Kinds " + std::to_string(to.version)), {}};
  std::vector<Index> image;
  for (const auto& k : from.kinds) image.push_back(detail::index_of(r.to.objects, image_kind(m, k.name)));
  r.extension = extend(r.from, r.to, image, "the map of kinds");
  return r;
}

// The script of a revision's categorical claim on its kinds, in kategoria's language.
inline std::string revision_script(const Ontology& from, const Ontology& to, const Mapping& m) {
  std::string s = "# The map of kinds of the revision of " + from.name + " from version " + std::to_string(from.version) + " to " + std::to_string(to.version) + ", generated.\n";
  s += detail::categories_of(from, "Old") + detail::categories_of(to, "New") + "functor Revision : OldKinds -> NewKinds {\n";
  for (const auto& k : from.kinds) s += "  " + k.name + " -> " + image_kind(m, k.name) + "\n";
  s += "}\n";
  return s;
}

struct Admission {
  std::vector<Check> checks;
  std::vector<std::string> changes;  // what the revision changes, by name
  Verdict verdict;
  bool admitted() const { return verdict.holds(); }
};

namespace detail {

inline Verdict as_premise(const std::string& claim, const Verdict& v) {
  if (v.holds()) return Verdict::yes(claim);
  if (v.fails()) return Verdict::no(claim, v.reason);
  return Verdict::unknown(claim, v.reason);
}

// The chain of an ordered axis's values as a category.
inline Category chain_of(const Axis& a, const std::string& version) {
  std::vector<std::vector<char>> leq(a.values.size(), std::vector<char>(a.values.size(), 0));
  for (std::size_t i = 0; i < a.values.size(); i++)
    for (std::size_t j = i; j < a.values.size(); j++) leq[i][j] = 1;
  return finite::preorder(a.values, leq, a.name + " " + version);
}

}  // namespace detail

// Whether a revision of an ontology is admitted with its mapping, and what it changes. The categorical claims are asked only
// when every other check holds.
inline Admission admit(const Ontology& from, const Ontology& to, const Mapping& m, const Conditions& cond = {}) {
  Admission a;
  const auto vf = verify(from, cond.requirements), vt = verify(to, cond.requirements);
  a.checks.push_back(detail::check("the ontology revised is admitted", detail::as_premise("the ontology revised is admitted", vf.verdict)));
  a.checks.push_back(detail::check("the revision is admitted as an ontology", detail::as_premise("the revision is admitted as an ontology", vt.verdict)));
  {
    const std::string c = "the mapping is between the two versions";
    const bool ok = from.name == to.name && m.from == from.version && m.to == to.version && to.version > from.version;
    a.checks.push_back(detail::check(c, ok ? Verdict::yes(c) : Verdict::no(c, "it maps " + std::to_string(m.from) + " to " + std::to_string(m.to) + "; the ontologies are " + from.name + " " +
                                                                                       std::to_string(from.version) + " and " + to.name + " " + std::to_string(to.version))));
  }
  {
    const std::string c = "every kind has an image, which keeps its register";
    std::string bad;
    for (const auto& k : from.kinds) {
      if (!bad.empty()) break;
      const std::string img = image_kind(m, k.name);
      if (!to.kind(img)) bad = k.name + " has no image (" + img + " is not in the revision)";
      else if (from.register_of(k.name) != to.register_of(img)) bad = k.name + " (" + from.register_of(k.name) + ") would become " + img + " (" + to.register_of(img) + ")";
    }
    a.checks.push_back(detail::check(c, detail::plain(c, bad)));
  }
  {
    const std::string c = "every value of an axis kept has an image";
    std::string bad;
    for (const auto& ax : from.axes) {
      const Axis* nx = to.axis(ax.name);
      if (!nx || !bad.empty()) continue;
      for (const auto& v : ax.values)
        if (const std::string img = image_value(m, ax.name, v); rank(*nx, img) < 0) {
          bad = ax.name + "'s value " + v + " has no image (" + img + " is no value of it in the revision)";
          break;
        }
    }
    a.checks.push_back(detail::check(c, detail::plain(c, bad)));
  }
  {
    const std::string c = "every relation has an image whose ends contain the images of its own, or is dropped";
    std::string bad;
    for (const auto& r : from.relations) {
      if (!bad.empty()) break;
      const std::string img = image_relation(m, r.name);
      if (img.empty()) continue;
      const Relation* nr = to.relation(img);
      if (!nr) bad = r.name + " has no image (" + img + " is not in the revision)";
      else if (!to.beneath(image_kind(m, r.from), nr->from) || !to.beneath(image_kind(m, r.to), nr->to))
        bad = r.name + " (" + r.from + " -> " + r.to + ") would become " + img + " (" + nr->from + " -> " + nr->to + "), which does not contain it";
    }
    a.checks.push_back(detail::check(c, detail::plain(c, bad)));
  }
  if (!cond.fixed.empty()) {
    const std::string c = "every fixed kind is sent to itself, and every kind keeps the fixed kind it reduces to";
    std::string bad;
    for (const auto& f : cond.fixed) {
      if (!bad.empty()) break;
      if (!from.kind(f) || !to.kind(f)) bad = "the fixed kind " + f + " is not in both versions";
      else if (image_kind(m, f) != f) bad = "the fixed kind " + f + " is sent to " + image_kind(m, f);
    }
    for (const auto& k : from.kinds) {
      if (!bad.empty()) break;
      const std::string was = from.reduces_to(k.name, cond.fixed), img = image_kind(m, k.name), now = to.reduces_to(img, cond.fixed);
      if (was != now) bad = k.name + " reduces to " + (was.empty() ? std::string("no fixed kind") : was) + ", and its image " + img + " to " + (now.empty() ? std::string("no fixed kind") : now);
    }
    a.checks.push_back(detail::check(c, detail::plain(c, bad)));
  }
  const bool ready = std::all_of(a.checks.begin(), a.checks.end(), [](const Check& c) { return c.verdict.holds(); });
  if (ready) {
    // Each ordered axis kept, ordered in both: its map of values as a functor of the chains, decided by kategoria.
    Verdict order = Verdict::yes(order_kept);
    std::size_t axes = 0, examined = 0;
    for (const auto& ax : from.axes) {
      const Axis* nx = to.axis(ax.name);
      if (!nx || !ax.ordered || !nx->ordered) continue;
      axes++;
      std::vector<Index> image;
      for (const auto& v : ax.values) image.push_back(static_cast<Index>(rank(*nx, image_value(m, ax.name, v))));
      const auto e = extend(detail::chain_of(ax, std::to_string(from.version)), detail::chain_of(*nx, std::to_string(to.version)), image, "the map of values of " + ax.name);
      examined += e.verdict.examined;
      if (!e.verdict.holds()) {
        order = e.verdict.fails() ? Verdict::no(order_kept, ax.name + "'s order is not kept: " + e.verdict.reason, examined) : Verdict::unknown(order_kept, e.verdict.reason, examined);
        for (const auto& p : e.verdict.evidence) order.with(p.role, p.value);
        break;
      }
    }
    if (order.holds()) order = Verdict::yes(order_kept, axes == 0 ? std::string("no ordered axis is kept ordered") : "the map of values of " + kernel::count(axes, "ordered axis", "ordered axes") + " is a functor of their chains", examined);
    a.checks.push_back(detail::check(order_kept, order, "category"));
    try {
      const auto km = kinds_map(from, to, m, cond.requirements.most_arrows);
      Verdict v = km.extension.verdict;
      v.claim = kinds_functor;
      a.checks.push_back(detail::check(kinds_functor, v, "category"));
    } catch (const std::exception& x) {
      a.checks.push_back(detail::check(kinds_functor, Verdict::unknown(kinds_functor, x.what()), "category"));
    }
  } else {
    a.checks.push_back(detail::check(order_kept, Verdict::unknown(order_kept, "it needs both ontologies admitted and every value mapped"), "category"));
    a.checks.push_back(detail::check(kinds_functor, Verdict::unknown(kinds_functor, "it needs both ontologies admitted and every kind mapped"), "category"));
  }
  // What changes, by name.
  for (const auto& k : from.kinds)
    if (image_kind(m, k.name) != k.name) a.changes.push_back("the kind " + k.name + " becomes " + image_kind(m, k.name));
  for (const auto& k : to.kinds) {
    bool hit = false;
    for (const auto& x : from.kinds) hit = hit || image_kind(m, x.name) == k.name;
    if (!hit) a.changes.push_back("the kind " + k.name + " is added" + (k.parent.empty() ? "" : ", under " + k.parent));
  }
  for (const auto& ax : from.axes)
    if (!to.axis(ax.name)) a.changes.push_back("the axis " + ax.name + " is dropped");
  for (const auto& ax : to.axes)
    if (!from.axis(ax.name)) a.changes.push_back("the axis " + ax.name + " is added");
  for (const auto& [axis, vals] : m.values)
    for (const auto& [o, n] : vals) a.changes.push_back("on " + axis + ", " + o + " becomes " + n);
  for (const auto& r : m.dropped) a.changes.push_back("the relation " + r + " is dropped");
  for (const auto& [o, n] : m.relations) a.changes.push_back("the relation " + o + " becomes " + n);
  for (const auto& r : to.relations)
    if (!from.relation(r.name)) {
      bool hit = false;
      for (const auto& [o, n] : m.relations) hit = hit || n == r.name;
      if (!hit) a.changes.push_back("the relation " + r.name + " is added (" + r.from + " -> " + r.to + ")");
    }
  a.verdict = all_of(a.checks, "the revision of " + from.name + " from version " + std::to_string(from.version) + " to " + std::to_string(to.version) + " is admitted");
  return a;
}

struct Migrated {
  Record record;
  std::vector<std::string> kept, lost;  // what was carried changed, and what did not survive, by name
  std::vector<Problem> problems;        // what the carried record lacks under the revision
};

// A record carried along an admitted revision.
inline Migrated migrate(const Record& r, const Ontology& from, const Ontology& to, const Mapping& m) {
  Migrated out;
  for (const auto& f : r.facts) {
    Fact g;
    g.id = f.id, g.text = f.text, g.kind = from.kind(f.kind) ? image_kind(m, f.kind) : f.kind;
    if (g.kind != f.kind) out.kept.push_back("fact " + f.id + ": " + f.kind + " is now " + g.kind);
    for (const auto& [axis, value] : f.axes) {
      const Axis* nx = to.axis(axis);
      if (!nx) {
        out.lost.push_back("fact " + f.id + ": " + axis + " = " + value + " (the revision has no axis " + axis + ")");
        continue;
      }
      if (!to.applies(*nx, g.kind)) {
        out.lost.push_back("fact " + f.id + ": " + axis + " = " + value + " (the revision does not describe " + g.kind + " on it)");
        continue;
      }
      const std::string img = image_value(m, axis, value);
      if (img != value) out.kept.push_back("fact " + f.id + ": " + axis + " " + value + " is now " + img);
      g.axes[axis] = img;
    }
    out.record.facts.push_back(std::move(g));
  }
  for (const auto& l : r.links) {
    const std::string img = image_relation(m, l.relation);
    if (img.empty()) {
      out.lost.push_back("link " + l.from + " " + l.relation + " " + l.to + " (the relation is dropped)");
      continue;
    }
    if (img != l.relation) out.kept.push_back("link " + l.from + " " + l.relation + " " + l.to + " is now " + img);
    out.record.links.push_back({img, l.from, l.to});
  }
  out.problems = problems(to, out.record);
  return out;
}

// Whether the record carried along the revision is, read as a set-valued functor, the left Kan extension of the record along the
// map of kinds (Proposition 9.10). The extension is kategoria's sets::left_kan; the comparison sends the class of (k, h, x) to the
// fact x, built from the extension's unit and action, and is verified to be well defined, a bijection at every kind and natural
// (sets::natural).
inline Verdict carried_as_extension(const Record& r, const Ontology& from, const Ontology& to, const Mapping& m, std::size_t most = 5000) {
  const std::string claim = "the record carried along the revision is the left Kan extension of the record along the map of kinds";
  {
    std::set<std::string> ids;
    for (const auto& f : r.facts) {
      if (f.id.empty() || !ids.insert(f.id).second) return Verdict::unknown(claim, "the record's ids are not distinct");
      if (!from.kind(f.kind)) return Verdict::unknown(claim, "the fact " + f.id + " is of " + f.kind + ", which is not a kind of the ontology revised");
    }
  }
  std::optional<KindsMap> km;
  try {
    km = kinds_map(from, to, m, most);
  } catch (const std::exception& x) {
    return Verdict::unknown(claim, x.what());
  }
  if (!km->extension.verdict.holds() || !km->extension.functor) return Verdict::unknown(claim, "it needs the map of kinds to be a functor: " + km->extension.verdict.reason);
  const Category &K = km->from, &L = km->to;
  const Functor& F = *km->extension.functor;
  const sets::Copresheaf X = copresheaf(from, K, r, "X"), Y = copresheaf(to, L, migrate(r, from, to, m).record, "Y");
  if (Verdict v = sets::verify(K, X); !v.holds()) return Verdict::no(claim, "the record is not a functor on the kinds revised: " + v.reason);
  if (Verdict v = sets::verify(L, Y); !v.holds()) return Verdict::no(claim, "the carried record is not a functor on the kinds of the revision: " + v.reason);
  const sets::Kan Lan = sets::left_kan(K, L, F, X);
  sets::Family psi(L.objects.size());
  for (Index d = 0; d < L.objects.size(); d++) psi[d].assign(Lan.extension.size(d), none);
  std::size_t examined = 0;
  for (Index c = 0; c < K.objects.size(); c++)
    for (Index x = 0; x < X.size(c); x++)
      for (Index h = 0; h < L.size(); h++) {
        if (L.dom(h) != F.objects[c]) continue;
        examined++;
        const Index d = L.cod(h), e = Lan.extension.action[h][Lan.comparison[c][x]];
        const auto& at = Y.elements[d];
        const auto y = std::find(at.begin(), at.end(), X.elements[c][x]);
        if (y == at.end()) return Verdict::no(claim, "the fact " + X.elements[c][x] + " is in the extension at " + L.objects[d] + " and not in the carried record there", examined).with("at", L.objects[d]);
        const Index target = static_cast<Index>(y - at.begin());
        if (psi[d][e] != none && psi[d][e] != target)
          return Verdict::no(claim, "two facts, " + at[psi[d][e]] + " and " + at[target] + ", fall in one class of the extension at " + L.objects[d], examined).with("at", L.objects[d]);
        psi[d][e] = target;
      }
  for (Index d = 0; d < L.objects.size(); d++)
    if (!sets::bijective(psi[d], Y.size(d)))
      return Verdict::no(claim, "at " + L.objects[d] + " the extension has " + kernel::count(Lan.extension.size(d), "element") + " and the carried record " + kernel::count(Y.size(d), "fact") + ", not one for one", examined)
          .with("at", L.objects[d]);
  if (Verdict v = sets::natural(L, Lan.extension, Y, psi); !v.holds()) return Verdict::no(claim, "the correspondence is not natural: " + v.reason, examined);
  return Verdict::yes(claim, "at each of the " + kernel::count(L.objects.size(), "kind") + " of the revision the classes of the extension are the carried facts beneath it, one for one, and the correspondence is natural", examined);
}

}  // namespace kategoria::ontologies
