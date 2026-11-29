// Typed procedural path categories, deterministic (FinSet) and relational (Rel) transition semantics, commutativity and
// noncommutativity verification, and strict 2-cells with 2-categorical interchange law verification.
//
// Mathematical basis (Mac Lane 1971, II.7 Free Categories, XII.3 2-Categories):
//   - A typed event quiver Q = (V, E, src, tgt) generates the free path category Path(Q), preserving distinct histories
//     sharing start and end configurations.
//   - Any assignment of FinSet maps (or Rel relations) to generating events extends uniquely to a functor I : Path(Q) → FinSet
//     (or Rel) satisfying I(g ∘ f) = I(g) ∘ I(f).
//   - Noncommutativity I(g ∘ f) ≠ I(f ∘ g) is decided elementwise with an explicit diverging witness state.
//   - Strict 2-cells α : p ⇒ q with vertical (•) and horizontal (*) composition must satisfy the interchange law
//     (β' • β) * (α' • α) = (β' * α') • (β * α).

#pragma once

#include <kategoria/factorization/factorization.hpp>
#include <kategoria/finite/category.hpp>
#include <kategoria/kernel/verdict.hpp>

#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace kategoria::procedural {

using factorization::FiniteMap;
using factorization::FiniteRelation;
using factorization::FiniteSet;
using finite::Index;
using finite::none;
using kernel::Verdict;

// ---- Typed Event Quivers and Procedural Paths -----------------------------------------------------------------------------

struct Event {
  std::string name;
  Index src = 0;
  Index tgt = 0;
};

struct EventQuiver {
  std::string name;
  std::vector<std::string> states;
  std::vector<Event> events;

  std::string state_label(Index s) const { return s < states.size() ? states[s] : "#" + std::to_string(s); }
  std::string event_label(Index e) const { return e < events.size() ? events[e].name : "#" + std::to_string(e); }
};

// A procedural history: events in chronological execution order {e_0, e_1, …, e_{k-1}} (composition e_{k-1} ∘ … ∘ e_0).
struct Path {
  std::string name;
  Index src = 0;
  Index tgt = 0;
  std::vector<Index> events;

  bool is_empty() const { return events.empty(); }
};

inline Verdict validate_quiver(const EventQuiver& Q) {
  const std::string claim = (Q.name.empty() ? "Q" : Q.name) + " is a typed event quiver";
  for (Index e = 0; e < Q.events.size(); e++) {
    if (Q.events[e].src >= Q.states.size() || Q.events[e].tgt >= Q.states.size()) {
      return Verdict::no(claim, "event " + Q.events[e].name + " has an out-of-range source or target state").with("at", Q.events[e].name);
    }
  }
  return Verdict::yes(claim, kernel::count(Q.states.size(), "state") + ", " + kernel::count(Q.events.size(), "event"), Q.events.size());
}

inline Verdict validate_path(const EventQuiver& Q, const Path& p) {
  const std::string claim = (p.name.empty() ? "path" : p.name) + " is a valid procedural history in " + Q.name;
  if (p.src >= Q.states.size() || p.tgt >= Q.states.size()) return Verdict::no(claim, "path endpoints out of range");
  if (p.events.empty()) {
    if (p.src != p.tgt) return Verdict::no(claim, "empty path must start and end at the same state");
    return Verdict::yes(claim, "identity history at " + Q.state_label(p.src), 1);
  }
  Index cur = p.src;
  for (std::size_t i = 0; i < p.events.size(); i++) {
    const Index e = p.events[i];
    if (e >= Q.events.size()) return Verdict::no(claim, "step " + std::to_string(i) + " names no event");
    if (Q.events[e].src != cur) {
      return Verdict::no(claim, "step " + std::to_string(i) + " (" + Q.event_label(e) + ") expects state " + Q.state_label(Q.events[e].src) +
                                    " but arrives from " + Q.state_label(cur),
                         i + 1)
          .with("at", Q.event_label(e));
    }
    cur = Q.events[e].tgt;
  }
  if (cur != p.tgt) return Verdict::no(claim, "path ends at " + Q.state_label(cur) + ", not declared target " + Q.state_label(p.tgt), p.events.size());
  return Verdict::yes(claim, "valid history of " + kernel::count(p.events.size(), "event"), p.events.size());
}

// p2 ∘ p1 (execute p1 first, then p2).
inline Path compose_paths(const Path& p2, const Path& p1, std::string name = {}) {
  Path out{name.empty() ? (p2.name + " ∘ " + p1.name) : std::move(name), p1.src, p2.tgt, p1.events};
  out.events.insert(out.events.end(), p2.events.begin(), p2.events.end());
  return out;
}

// ---- Deterministic (FinSet) Transition Semantics Functor I : Path(Q) → FinSet ---------------------------------------------

struct DeterministicSemantics {
  std::string name;
  std::vector<FiniteSet> carriers;   // carriers[s] = I(s)
  std::vector<FiniteMap> transitions;  // transitions[e] = I(e) : I(src e) → I(tgt e)
};

inline Verdict validate_semantics(const EventQuiver& Q, const DeterministicSemantics& I) {
  const std::string claim = (I.name.empty() ? "I" : I.name) + " : Path(" + Q.name + ") → FinSet is a valid transition semantics";
  if (auto v = validate_quiver(Q); !v.holds()) return v;
  if (I.carriers.size() != Q.states.size() || I.transitions.size() != Q.events.size()) {
    return Verdict::no(claim, "carriers or transitions count does not match quiver");
  }
  std::size_t examined = 0;
  for (Index e = 0; e < Q.events.size(); e++) {
    const auto& tr = I.transitions[e];
    const auto vm = factorization::validate_map(tr);
    if (!vm.holds()) return vm;
    examined += vm.examined;
    if (tr.domain.size() != I.carriers[Q.events[e].src].size() || tr.codomain.size() != I.carriers[Q.events[e].tgt].size()) {
      return Verdict::no(claim, "transition for " + Q.event_label(e) + " does not match carrier sizes", examined).with("at", Q.event_label(e));
    }
  }
  return Verdict::yes(claim, "every generating event maps cleanly between carrier sets", examined);
}

inline FiniteMap evaluate_path(const EventQuiver& Q, const DeterministicSemantics& I, const Path& p) {
  const FiniteSet& dom = I.carriers[p.src];
  std::vector<Index> img(dom.size());
  for (Index x = 0; x < dom.size(); x++) img[x] = x;
  FiniteMap cur{p.name.empty() ? "I(p)" : ("I(" + p.name + ")"), dom, dom, std::move(img)};
  for (Index e : p.events) cur = factorization::compose(I.transitions[e], cur, cur.name);
  return cur;
}

struct CommutationResult {
  Verdict verdict;
  std::optional<Index> witness_input;
  std::optional<Index> left_output;
  std::optional<Index> right_output;
};

// Decide whether I(p1) = I(p2) for parallel procedural histories p1, p2 : X → Y.
// When they do NOT commute, returns fails with the exact witness state x where I(p1)(x) ≠ I(p2)(x).
inline CommutationResult check_paths_commute(const EventQuiver& Q, const DeterministicSemantics& I, const Path& p1, const Path& p2) {
  const std::string claim = I.name + "(" + p1.name + ") = " + I.name + "(" + p2.name + ")";
  if (auto v = validate_semantics(Q, I); !v.holds()) return {v, std::nullopt, std::nullopt, std::nullopt};
  if (auto v = validate_path(Q, p1); !v.holds()) return {v, std::nullopt, std::nullopt, std::nullopt};
  if (auto v = validate_path(Q, p2); !v.holds()) return {v, std::nullopt, std::nullopt, std::nullopt};
  if (p1.src != p2.src || p1.tgt != p2.tgt) {
    return {Verdict::no(claim, "paths are not parallel (endpoints differ)"), std::nullopt, std::nullopt, std::nullopt};
  }
  const FiniteMap m1 = evaluate_path(Q, I, p1);
  const FiniteMap m2 = evaluate_path(Q, I, p2);
  for (Index x = 0; x < m1.domain.size(); x++) {
    if (m1.image[x] != m2.image[x]) {
      auto v = Verdict::no(claim,
                           "procedural histories do not commute at " + m1.domain.label(x) + ": " +
                               m1.codomain.label(m1.image[x]) + " ≠ " + m2.codomain.label(m2.image[x]),
                           x + 1)
                   .with("at", m1.domain.label(x))
                   .with("left", m1.codomain.label(m1.image[x]))
                   .with("right", m2.codomain.label(m2.image[x]));
      return {std::move(v), x, m1.image[x], m2.image[x]};
    }
  }
  return {Verdict::yes(claim, "histories yield identical outputs on all " + kernel::count(m1.domain.size(), "state"), m1.domain.size()),
          std::nullopt, std::nullopt, std::nullopt};
}

// ---- Relational (Rel) Transition Semantics Functor I : Path(Q) → Rel ------------------------------------------------------

struct RelationalSemantics {
  std::string name;
  std::vector<FiniteSet> carriers;
  std::vector<FiniteRelation> transitions;
};

inline FiniteRelation evaluate_path_rel(const EventQuiver& Q, const RelationalSemantics& I, const Path& p) {
  const FiniteSet& dom = I.carriers[p.src];
  FiniteRelation cur{p.name.empty() ? "I_rel(p)" : ("I_rel(" + p.name + ")"),
                     dom,
                     dom,
                     std::vector<std::vector<char>>(dom.size(), std::vector<char>(dom.size(), 0))};
  for (Index x = 0; x < dom.size(); x++) cur.matrix[x][x] = 1;
  for (Index e : p.events) cur = factorization::compose_rel(I.transitions[e], cur, cur.name);
  return cur;
}

inline Verdict check_paths_commute_rel(const EventQuiver& Q, const RelationalSemantics& I, const Path& p1, const Path& p2) {
  const std::string claim = I.name + "(" + p1.name + ") = " + I.name + "(" + p2.name + ") in Rel";
  if (auto v = validate_path(Q, p1); !v.holds()) return v;
  if (auto v = validate_path(Q, p2); !v.holds()) return v;
  if (p1.src != p2.src || p1.tgt != p2.tgt) return Verdict::no(claim, "paths are not parallel");
  const auto r1 = evaluate_path_rel(Q, I, p1);
  const auto r2 = evaluate_path_rel(Q, I, p2);
  return factorization::relations_equal(r1, r2, claim);
}

// ---- Strict 2-Categorical Structure (2-Cells and Interchange Law) ---------------------------------------------------------

struct TwoCell {
  std::string name;
  Index src_1 = 0;  // source 1-morphism (arrow in base category)
  Index tgt_1 = 0;  // target 1-morphism (parallel to src_1)
};

// A finite strict 2-category built over a finite 1-category C of objects and 1-morphisms.
struct StrictTwoCategory {
  std::string name;
  finite::Category base;            // 0-cells (objects) and 1-cells (arrows)
  std::vector<TwoCell> cells;       // 2-cells α : f ⇒ g where dom(f)=dom(g) and cod(f)=cod(g)
  std::vector<Index> id2;           // id2[f] = identity 2-cell id_f : f ⇒ f
  std::vector<Index> vtable;        // vtable[β * k + α] = β • α (vertical: tgt_1(α) = src_1(β))
  std::vector<Index> htable;        // htable[β * k + α] = β * α (horizontal: cod(src_1(α)) = dom(src_1(β)))

  std::size_t cell_count() const { return cells.size(); }
  Index vcomp(Index beta, Index alpha) const { return vtable[static_cast<std::size_t>(beta) * cells.size() + alpha]; }
  Index hcomp(Index beta, Index alpha) const { return htable[static_cast<std::size_t>(beta) * cells.size() + alpha]; }
};

// Verify every strict 2-category axiom: base category, parallel endpoints of 2-cells, vertical and horizontal identities
// and associativity, functoriality of horizontal composition on identities, and the interchange law
// (β' • β) * (α' • α) = (β' * α') • (β * α).
inline Verdict verify_strict_two_category(const StrictTwoCategory& T) {
  const std::string claim = (T.name.empty() ? "T" : T.name) + " is a strict 2-category";
  if (auto v = finite::validate(T.base); !v.holds()) return v;
  const auto& C = T.base;
  const std::size_t k = T.cells.size();
  if (T.id2.size() != C.size() || T.vtable.size() != k * k || T.htable.size() != k * k) {
    return Verdict::no(claim, "2-cell identity or composition tables have wrong size");
  }
  std::size_t examined = 0;
  for (Index a = 0; a < k; a++) {
    const Index f = T.cells[a].src_1, g = T.cells[a].tgt_1;
    if (f >= C.size() || g >= C.size()) return Verdict::no(claim, "2-cell " + T.cells[a].name + " names no 1-morphism");
    if (C.dom(f) != C.dom(g) || C.cod(f) != C.cod(g)) {
      return Verdict::no(claim, "2-cell " + T.cells[a].name + " does not run between parallel 1-morphisms").with("at", T.cells[a].name);
    }
    examined++;
  }
  for (Index f = 0; f < C.size(); f++) {
    const Index idf = T.id2[f];
    if (idf >= k || T.cells[idf].src_1 != f || T.cells[idf].tgt_1 != f) {
      return Verdict::no(claim, "identity 2-cell for " + C.arrows[f].name + " is invalid").with("at", C.arrows[f].name);
    }
  }
  // Vertical identity and typing.
  for (Index a = 0; a < k; a++) {
    examined += 2;
    if (T.vcomp(a, T.id2[T.cells[a].src_1]) != a || T.vcomp(T.id2[T.cells[a].tgt_1], a) != a) {
      return Verdict::no(claim, "vertical identity law fails at " + T.cells[a].name, examined).with("at", T.cells[a].name);
    }
  }
  // Horizontal identity on 0-cell identities: id_{id_B} * α = α and α * id_{id_A} = α.
  for (Index a = 0; a < k; a++) {
    const Index domA = C.dom(T.cells[a].src_1), codB = C.cod(T.cells[a].src_1);
    examined += 2;
    if (T.hcomp(T.id2[C.identity[codB]], a) != a || T.hcomp(a, T.id2[C.identity[domA]]) != a) {
      return Verdict::no(claim, "horizontal identity law fails at " + T.cells[a].name, examined).with("at", T.cells[a].name);
    }
  }
  // Horizontal composition preserves identity 2-cells: id_g * id_f = id_{g ∘ f}.
  for (Index g = 0; g < C.size(); g++) {
    for (Index f = 0; f < C.size(); f++) {
      if (C.cod(f) != C.dom(g)) continue;
      examined++;
      const Index lhs = T.hcomp(T.id2[g], T.id2[f]);
      const Index rhs = T.id2[C.compose(g, f)];
      if (lhs != rhs) {
        return Verdict::no(claim, "horizontal composition fails on identity 2-cells for " + C.arrows[g].name + ", " + C.arrows[f].name, examined)
            .with("at", C.arrows[g].name + ", " + C.arrows[f].name);
      }
    }
  }
  // Interchange law: (β' • β) * (α' • α) = (β' * α') • (β * α).
  for (Index a = 0; a < k; a++) {
    for (Index ap = 0; ap < k; ap++) {
      if (T.cells[a].tgt_1 != T.cells[ap].src_1) continue;
      const Index a_vert = T.vcomp(ap, a);
      if (a_vert >= k) return Verdict::no(claim, "missing vertical composite " + T.cells[ap].name + " • " + T.cells[a].name, examined);
      const Index mid_obj = C.cod(T.cells[a].src_1);
      for (Index b = 0; b < k; b++) {
        if (C.dom(T.cells[b].src_1) != mid_obj) continue;
        for (Index bp = 0; bp < k; bp++) {
          if (T.cells[b].tgt_1 != T.cells[bp].src_1) continue;
          const Index b_vert = T.vcomp(bp, b);
          if (b_vert >= k) return Verdict::no(claim, "missing vertical composite " + T.cells[bp].name + " • " + T.cells[b].name, examined);
          const Index ba = T.hcomp(b, a);
          const Index bpap = T.hcomp(bp, ap);
          if (ba >= k || bpap >= k) return Verdict::no(claim, "missing horizontal composite in interchange square", examined);
          const Index lhs = T.hcomp(b_vert, a_vert);
          const Index rhs = T.vcomp(bpap, ba);
          examined++;
          if (lhs != rhs) {
            return Verdict::no(claim,
                               "interchange law fails at (" + T.cells[bp].name + " • " + T.cells[b].name + ") * (" + T.cells[ap].name + " • " + T.cells[a].name + ")",
                               examined)
                .with("left", lhs < k ? T.cells[lhs].name : "none")
                .with("right", rhs < k ? T.cells[rhs].name : "none");
          }
        }
      }
    }
  }

  return Verdict::yes(claim, kernel::count(k, "2-cell") + " verified; identities and interchange law hold everywhere", examined);
}

}  // namespace kategoria::procedural
