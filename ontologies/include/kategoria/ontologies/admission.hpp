// The admission of an ontology: its constraints, and its categorical claims decided by kategoria (docs/theory.md §9, Definition 9.2).
//
// The constraints are read off the declaration: names distinct; registers declared and every kind in one; kinds a forest; a
// kind's register at or below its parent's; axes with values on declared kinds, required only where they apply; relations
// on declared kinds. The categorical claims are asked of the categories the declaration generates, and decided by kategoria's
// own constructions, not read off the declaration:
//
//   the registers form an order   the free category on the covers r_i -> r_{i+1} is thin (finite::is_thin);
//   the kinds form an order       the free category on the arrows k -> parent(k) is thin (Proposition 9.3);
//   the kinds have one root       that category has a terminal object (limits::terminal), asked only when required
//                                 (Proposition 9.6);
//   the register is a functor     the map of kinds to their registers extends to a functor Kinds -> Registers (extend,
//                                 Proposition 9.4), verified by functors::verify.
//
// The categorical claims are asked only of a declaration whose constraints hold, so that kategoria is never asked about a
// forest that is not one; otherwise they are undecided, with the reason. The same claims are written in kategoria's language
// by categorical_script, for a reader or a page; the checks hold the two routes to one answer.
#pragma once

#include <kategoria/functors/functor.hpp>
#include <kategoria/limits/limits.hpp>
#include <kategoria/ontologies/ontology.hpp>
#include <kategoria/presentations/presentation.hpp>

#include <algorithm>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

namespace kategoria::ontologies {

using finite::Category;
using finite::Index;
using finite::none;
using functors::Functor;

// A named check and its verdict; its kind is "constraint" (read off the declaration) or "category" (decided by kategoria).
struct Check {
  std::string name;
  Verdict verdict;
  std::string kind;
};

// The verdict of several checks together: fails when any fails, holds when all hold, undecided otherwise; the first check
// that fails, or else the first undecided, is named.
inline Verdict all_of(const std::vector<Check>& checks, const std::string& claim) {
  std::size_t held = 0;
  for (const auto& c : checks) {
    if (c.verdict.fails()) return Verdict::no(claim, c.name + ": " + c.verdict.reason, checks.size()).with("at", c.name);
    held += c.verdict.holds();
  }
  if (held == checks.size()) return Verdict::yes(claim, kernel::count(held, "check") + " hold", checks.size());
  for (const auto& c : checks)
    if (!c.verdict.holds()) return Verdict::unknown(claim, c.name + ": " + c.verdict.reason, checks.size()).with("at", c.name);
  return Verdict::unknown(claim, "undecided", checks.size());
}

// What is asked of an ontology beyond its constraints.
struct Requirements {
  bool one_root = false;          // the kinds have one root, a terminal object of their order
  std::size_t most_arrows = 5000;  // the order of kinds is built whole only up to this many arrows
};

// The names of the claims, as checks report them.
inline constexpr const char* registers_order = "the registers form an order";
inline constexpr const char* kinds_order = "the kinds form an order";
inline constexpr const char* one_root_claim = "the kinds have one root";
inline constexpr const char* register_functor = "the register of a kind is a functor of their orders";
inline constexpr const char* register_constraint = "a kind's register lies at or below its parent's";

namespace detail {

inline Check check(std::string name, Verdict v, std::string kind = "constraint") { return {std::move(name), std::move(v), std::move(kind)}; }

inline Verdict plain(const std::string& claim, const std::string& bad) { return bad.empty() ? Verdict::yes(claim) : Verdict::no(claim, bad); }

inline std::string duplicated(const std::vector<std::string>& names) {
  std::set<std::string> seen;
  for (const auto& n : names)
    if (!seen.insert(n).second) return n;
  return {};
}

inline Index index_of(const std::vector<std::string>& names, const std::string& n) {
  for (Index i = 0; i < names.size(); i++)
    if (names[i] == n) return i;
  return none;
}

// The free category on a quiver with no equations, built whole; throws std::length_error past `most` arrows.
inline Category free_category(std::string name, std::vector<std::string> objects, std::vector<presentations::Edge> edges, std::size_t most) {
  presentations::Presentation P;
  P.name = std::move(name);
  P.quiver.objects = std::move(objects);
  P.quiver.edges = std::move(edges);
  const auto K = presentations::complete(P);
  auto built = presentations::category(P, K, most);
  if (!built) throw std::length_error(P.name + " has more than " + std::to_string(most) + " arrows: it is not built whole");
  return std::move(built->category);
}

}  // namespace detail

// The order of the registers as a category: the free category on the covers r_i -> r_{i+1}, a chain (thin when the names are
// distinct).
inline Category registers_category(const Ontology& o, std::string name = "Registers") {
  std::vector<presentations::Edge> edges;
  for (Index i = 0; i + 1 < o.registers.size(); i++) edges.push_back({o.registers[i] + "≤" + o.registers[i + 1], i, i + 1});
  return detail::free_category(std::move(name), o.registers, std::move(edges), o.registers.size() * o.registers.size() + 1);
}

// The order of the kinds as a category: the free category on the arrows from each kind to its parent, its objects the kinds in
// the order declared. Throws std::invalid_argument when a parent is not declared, and std::length_error past `most` arrows
// (a kind beneath itself generates arrows without end, Proposition 9.3).
inline Category kinds_category(const Ontology& o, std::size_t most = 5000, std::string name = "Kinds") {
  std::vector<std::string> objects;
  for (const auto& k : o.kinds) objects.push_back(k.name);
  std::vector<presentations::Edge> edges;
  for (Index i = 0; i < o.kinds.size(); i++) {
    const auto& k = o.kinds[i];
    if (k.parent.empty()) continue;
    const Index p = detail::index_of(objects, k.parent);
    if (p == none) throw std::invalid_argument("kategoria::ontologies: " + k.name + " is a kind of " + k.parent + ", which is not declared");
    edges.push_back({k.name + "≤" + k.parent, i, p});
  }
  return detail::free_category(std::move(name), std::move(objects), std::move(edges), most);
}

// A functor between thin categories given by its objects: each arrow a -> b is sent to the one arrow between the images
// (Proposition 9.4). When some arrow has no arrow between its images, the answer fails at it; what is built is verified by
// functors::verify, which shares none of this code.
struct Extension {
  Verdict verdict;
  std::optional<Functor> functor;
};

inline Extension extend(const Category& C, const Category& D, const std::vector<Index>& objects, const std::string& name) {
  const std::string claim = name + " is a functor " + C.name + " → " + D.name;
  Extension e;
  if (objects.size() != C.objects.size()) return e.verdict = Verdict::no(claim, "it is not given on every object"), e;
  for (Index a = 0; a < objects.size(); a++)
    if (objects[a] >= D.objects.size()) return e.verdict = Verdict::no(claim, "it sends " + C.objects[a] + " to no object").with("at", C.objects[a]), e;
  if (!finite::is_thin(D)) return e.verdict = Verdict::unknown(claim, D.name + " is not thin, so the images of the objects do not fix the arrows"), e;
  Functor F{name, objects, std::vector<Index>(C.size(), none)};
  for (Index f = 0; f < C.size(); f++) {
    const Index a = objects[C.dom(f)], b = objects[C.cod(f)];
    const auto h = D.hom(a, b);
    if (h.empty())
      return e.verdict = Verdict::no(claim, "the arrow " + C.arrows[f].name + " from " + C.objects[C.dom(f)] + " to " + C.objects[C.cod(f)] + " would run from " + D.objects[a] + " to " + D.objects[b] +
                                                ", and there is no arrow between them", f + 1)
                             .with("at", C.arrows[f].name)
                             .with("left", D.objects[a])
                             .with("right", D.objects[b]),
             e;
    F.arrows[f] = h.front();
  }
  e.verdict = functors::verify(C, D, F);
  if (e.verdict.holds()) e.functor = std::move(F);
  return e;
}

// The constraints of an ontology, each named, read off the declaration.
inline std::vector<Check> constraints(const Ontology& o) {
  std::vector<Check> out;
  {
    std::vector<std::string> names;
    for (const auto& k : o.kinds) names.push_back(k.name);
    std::string dup = detail::duplicated(names);
    if (dup.empty()) {
      names.clear();
      for (const auto& a : o.axes) names.push_back(a.name);
      dup = detail::duplicated(names);
    }
    if (dup.empty()) {
      names.clear();
      for (const auto& r : o.relations) names.push_back(r.name);
      dup = detail::duplicated(names);
    }
    if (dup.empty()) dup = detail::duplicated(o.registers);
    for (const auto& a : o.axes)
      if (dup.empty() && !detail::duplicated(a.values).empty()) dup = a.name + "'s value " + detail::duplicated(a.values);
    out.push_back(detail::check("names are distinct", dup.empty() ? Verdict::yes("names are distinct") : Verdict::no("names are distinct", dup + " is declared twice")));
  }
  {
    const std::string c = "there are registers, and every kind is in one, inherited or stated";
    std::string bad;
    if (o.registers.empty()) bad = "no registers are declared";
    for (const auto& k : o.kinds) {
      if (!bad.empty()) break;
      if (!k.register_.empty() && o.register_index(k.register_) < 0) bad = k.name + " is in " + k.register_ + ", which is not declared";
      else if (o.register_of(k.name).empty()) bad = k.name + " is in no register";
    }
    out.push_back(detail::check(c, detail::plain(c, bad)));
  }
  {
    const std::string c = "kinds form a forest without cycles";
    std::string bad;
    for (const auto& k : o.kinds) {
      if (!bad.empty()) break;
      if (!k.parent.empty() && !o.kind(k.parent)) bad = k.name + " is a kind of " + k.parent + ", which is not declared";
      std::string at = k.name;
      for (std::size_t steps = 0; bad.empty() && steps <= o.kinds.size() + 1; steps++) {
        const Kind* x = o.kind(at);
        if (!x || x->parent.empty()) break;
        at = x->parent;
        if (at == k.name) bad = k.name + " is beneath itself";
      }
    }
    out.push_back(detail::check(c, detail::plain(c, bad)));
  }
  {
    const std::string c = register_constraint;
    std::string bad;
    for (const auto& k : o.kinds)
      if (bad.empty() && !k.parent.empty() && o.kind(k.parent) && o.register_index(o.register_of(k.name)) > o.register_index(o.register_of(k.parent)))
        bad = k.name + " (" + o.register_of(k.name) + ") is a kind of " + k.parent + " (" + o.register_of(k.parent) + ")";
    out.push_back(detail::check(c, detail::plain(c, bad)));
  }
  {
    const std::string c = "every axis has values and applies to declared kinds, required only where it applies";
    std::string bad;
    for (const auto& a : o.axes) {
      if (!bad.empty()) break;
      if (a.values.empty()) bad = a.name + " has no values";
      for (const auto& k : a.applies)
        if (bad.empty() && !o.kind(k)) bad = a.name + " applies to " + k + ", which is not declared";
      for (const auto& k : a.requires_) {
        if (!bad.empty()) break;
        if (!o.kind(k)) bad = a.name + " is required for " + k + ", which is not declared";
        else if (!o.applies(a, k)) bad = a.name + " is required for " + k + ", to which it does not apply";
      }
    }
    out.push_back(detail::check(c, detail::plain(c, bad)));
  }
  {
    const std::string c = "relations join declared kinds";
    std::string bad;
    for (const auto& r : o.relations)
      if (bad.empty() && (!o.kind(r.from) || !o.kind(r.to))) bad = r.name + " joins " + r.from + " to " + r.to + ", not both declared";
    out.push_back(detail::check(c, detail::plain(c, bad)));
  }
  return out;
}

namespace detail {

inline std::string categories_of(const Ontology& o, const std::string& prefix) {
  std::string s = "category " + prefix + "Kinds {\n  objects";
  for (std::size_t i = 0; i < o.kinds.size(); i++) s += (i ? ", " : " ") + o.kinds[i].name;
  s += "\n";
  for (std::size_t i = 0; i < o.kinds.size(); i++)
    if (!o.kinds[i].parent.empty()) s += "  k" + std::to_string(i) + " : " + o.kinds[i].name + " -> " + o.kinds[i].parent + "\n";
  s += "}\n";
  return s;
}

}  // namespace detail

// The script of an ontology's categorical claims, in kategoria's language: the same claims verify decides, for a reader, a page
// or kategoria's script session.
inline std::string categorical_script(const Ontology& o, const Requirements& req = {}) {
  std::string s = "# The categorical claims of the ontology " + o.name + ", version " + std::to_string(o.version) + ", generated.\n";
  s += "category Registers {\n  objects";
  for (std::size_t i = 0; i < o.registers.size(); i++) s += (i ? ", " : " ") + o.registers[i];
  s += "\n";
  for (std::size_t i = 0; i + 1 < o.registers.size(); i++) s += "  r" + std::to_string(i) + " : " + o.registers[i] + " -> " + o.registers[i + 1] + "\n";
  s += "}\ncheck Registers is thin\n";
  s += detail::categories_of(o, "");
  s += "check Kinds is thin\n";
  if (req.one_root) s += "find terminal in Kinds\n";
  s += "functor InRegister : Kinds -> Registers {\n";
  for (const auto& k : o.kinds) s += "  " + k.name + " -> " + o.register_of(k.name) + "\n";
  s += "}\n";
  return s;
}

struct Verification {
  std::vector<Check> checks;
  Verdict verdict;
  bool admitted() const { return verdict.holds(); }
};

// Every check of an ontology, and whether it is admitted: the constraints, then the categorical claims.
inline Verification verify(const Ontology& o, const Requirements& req = {}) {
  Verification v;
  v.checks = constraints(o);
  std::vector<std::string> claims = {registers_order, kinds_order};
  if (req.one_root) claims.push_back(one_root_claim);
  claims.push_back(register_functor);
  const bool sound = std::all_of(v.checks.begin(), v.checks.end(), [](const Check& c) { return c.verdict.holds(); });
  const std::size_t base = v.checks.size();
  auto pending = [&](const std::string& why) {  // the claims not yet answered, each undecided with the reason
    for (std::size_t k = v.checks.size() - base; k < claims.size(); k++) v.checks.push_back(detail::check(claims[k], Verdict::unknown(claims[k], why), "category"));
  };
  if (!sound) {
    pending("it needs a declaration whose constraints hold");
  } else {
    try {
      const Category R = registers_category(o), K = kinds_category(o, req.most_arrows);
      v.checks.push_back(detail::check(registers_order,
                                       finite::is_thin(R) ? Verdict::yes(registers_order, "the category the covers generate has " + kernel::count(R.size(), "arrow") + ", at most one between two registers", R.size())
                                                          : Verdict::no(registers_order, "two of its arrows are parallel"),
                                       "category"));
      v.checks.push_back(detail::check(kinds_order,
                                       finite::is_thin(K) ? Verdict::yes(kinds_order, "the category the parents generate has " + kernel::count(K.size(), "arrow") + ", at most one between two kinds", K.size())
                                                          : Verdict::no(kinds_order, "two of its arrows are parallel"),
                                       "category"));
      if (req.one_root) {
        const auto T = limits::terminal(K);
        if (T.verdict.holds() && T.cone) {
          v.checks.push_back(detail::check(one_root_claim, Verdict::yes(one_root_claim, K.objects[T.cone->apex] + " is a terminal object: every kind is beneath it, by one arrow", T.verdict.examined).with("witness", K.objects[T.cone->apex]), "category"));
        } else {
          const auto roots = o.roots();
          std::string named;
          for (std::size_t i = 0; i < roots.size(); i++) named += (i ? (i + 1 == roots.size() ? " and " : ", ") : "") + roots[i];
          v.checks.push_back(detail::check(one_root_claim,
                                           Verdict::no(one_root_claim, "the kinds have no terminal object (" + T.verdict.reason + "): " + (roots.empty() ? std::string("there are no kinds") : named + " are roots"), T.verdict.examined),
                                           "category"));
        }
      }
      std::vector<Index> image;
      for (const auto& k : o.kinds) image.push_back(static_cast<Index>(o.register_index(o.register_of(k.name))));
      const auto e = extend(K, R, image, "InRegister");
      v.checks.push_back(detail::check(register_functor, e.verdict, "category"));
    } catch (const std::exception& x) {
      pending(x.what());
    }
  }
  v.verdict = all_of(v.checks, "the ontology " + o.name + " (version " + std::to_string(o.version) + ") is admitted");
  return v;
}

}  // namespace kategoria::ontologies
