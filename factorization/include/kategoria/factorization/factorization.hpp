// Factorization, quotients, relational semantics (Rel), contextual naturality, update commutation, and trajectory
// realisability for finite systems.
//
// Mathematical basis (Riehl 2016, Category Theory in Context, §3.1; Fong & Spivak 2019, Seven Sketches in Compositionality):
//   - Surjective e : H → S is the coequalizer of its kernel pair H ×_S H. Hence a unique d : S → R with q = d ∘ e exists
//     iff e(h₁) = e(h₂) ⇒ q(h₁) = q(h₂) for all h₁, h₂ ∈ H.
//   - Naturality of factorisation: for natural q : H ⇒ R (componentwise surjective) and j : H ⇒ A, componentwise factorisation
//     j_c = π_c ∘ q_c yields a unique natural transformation π : R ⇒ A.
//   - Update commutation: q ∘ T = T̄ ∘ q holds for a unique T̄ iff q(h₁) = q(h₂) ⇒ q(T(h₁)) = q(T(h₂)).
//   - Relational soundness: in Rel, q ∘ T ⊆ T̄ ∘ q holds iff ∀ h, (q(h), q(T(h))) ∈ T̄.
//   - Trajectory realisability: an abstract path r₀ → r₁ → … → r_k permitted by T̄ is realisable iff ∃ h₀ ∈ H with
//     q(T^i(h₀)) = r_i for all 0 ≤ i ≤ k.
//
// Invariant 5 (search and check apart): every constructed factor d, π, or T̄ is verified by an independent checker before
// Verdict::holds is returned; every spurious trajectory is verified against all h₀ ∈ H.

#pragma once

#include <kategoria/finite/category.hpp>
#include <kategoria/kernel/verdict.hpp>
#include <kategoria/sets/copresheaf.hpp>

#include <algorithm>
#include <cstddef>
#include <deque>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace kategoria::factorization {

using finite::Category;
using finite::Index;
using finite::none;
using kernel::Verdict;

struct FiniteSet {
  std::string name;
  std::vector<std::string> elements;

  std::size_t size() const { return elements.size(); }
  std::string label(Index i) const { return i < elements.size() ? elements[i] : "#" + std::to_string(i); }
};

struct FiniteMap {
  std::string name;
  FiniteSet domain, codomain;
  std::vector<Index> image;  // image[x] ∈ {0, …, codomain.size() - 1}

  Index apply(Index x) const { return image[x]; }
};

struct FiniteRelation {
  std::string name;
  FiniteSet domain, codomain;
  std::vector<std::vector<char>> matrix;  // matrix[x][y] == 1 iff (x, y) ∈ R

  bool holds(Index x, Index y) const { return x < matrix.size() && y < matrix[x].size() && matrix[x][y] != 0; }
};

// ---- Validation and basic algebra of FinSet and Rel -----------------------------------------------------------------------

inline Verdict validate_map(const FiniteMap& f) {
  const std::string claim = (f.name.empty() ? "f" : f.name) + " : " + f.domain.name + " → " + f.codomain.name + " is a total map";
  if (f.image.size() != f.domain.size()) {
    return Verdict::no(claim, "image size (" + std::to_string(f.image.size()) + ") does not match domain size (" + std::to_string(f.domain.size()) + ")");
  }
  for (Index x = 0; x < f.domain.size(); x++) {
    if (f.image[x] >= f.codomain.size()) {
      return Verdict::no(claim, "image at " + f.domain.label(x) + " is out of range").with("at", f.domain.label(x));
    }
  }
  return Verdict::yes(claim, "defined on all " + kernel::count(f.domain.size(), "element"), f.domain.size());
}

inline Verdict validate_relation(const FiniteRelation& R) {
  const std::string claim = (R.name.empty() ? "R" : R.name) + " ⊆ " + R.domain.name + " × " + R.codomain.name + " is a well-shaped relation";
  if (R.matrix.size() != R.domain.size()) return Verdict::no(claim, "row count does not match domain size");
  for (Index x = 0; x < R.domain.size(); x++) {
    if (R.matrix[x].size() != R.codomain.size()) return Verdict::no(claim, "column count at " + R.domain.label(x) + " does not match codomain size").with("at", R.domain.label(x));
  }
  return Verdict::yes(claim, "shape " + std::to_string(R.domain.size()) + " × " + std::to_string(R.codomain.size()), R.domain.size() * R.codomain.size());
}

inline Verdict is_surjective(const FiniteMap& f) {
  const auto vm = validate_map(f);
  if (!vm.holds()) return vm;
  const std::string claim = (f.name.empty() ? "f" : f.name) + " is surjective onto " + f.codomain.name;
  std::vector<char> hit(f.codomain.size(), 0);
  for (Index x = 0; x < f.domain.size(); x++) hit[f.image[x]] = 1;
  for (Index y = 0; y < f.codomain.size(); y++) {
    if (!hit[y]) {
      return Verdict::no(claim, f.codomain.label(y) + " has no preimage", f.domain.size()).with("missing", f.codomain.label(y));
    }
  }
  return Verdict::yes(claim, "every element of " + f.codomain.name + " has a preimage", f.domain.size());
}

// g ∘ f (g after f).
inline FiniteMap compose(const FiniteMap& g, const FiniteMap& f, std::string name = {}) {
  FiniteMap out{name.empty() ? (g.name + " ∘ " + f.name) : std::move(name), f.domain, g.codomain, {}};
  out.image.resize(f.domain.size());
  for (Index x = 0; x < f.domain.size(); x++) out.image[x] = g.image[f.image[x]];
  return out;
}

inline Verdict maps_equal(const FiniteMap& lhs, const FiniteMap& rhs, std::string claim = {}) {
  if (claim.empty()) claim = lhs.name + " = " + rhs.name;
  if (lhs.domain.size() != rhs.domain.size() || lhs.codomain.size() != rhs.codomain.size()) {
    return Verdict::no(claim, "maps do not share domain and codomain sizes");
  }
  for (Index x = 0; x < lhs.domain.size(); x++) {
    if (lhs.image[x] != rhs.image[x]) {
      return Verdict::no(claim, "maps differ at " + lhs.domain.label(x), x + 1)
          .with("at", lhs.domain.label(x))
          .with("left", lhs.codomain.label(lhs.image[x]))
          .with("right", rhs.codomain.label(rhs.image[x]));
    }
  }
  return Verdict::yes(claim, "maps agree at all " + kernel::count(lhs.domain.size(), "element"), lhs.domain.size());
}

// Kernel pair H ×_S H = {(h₁, h₂) : e(h₁) = e(h₂)}.
inline std::vector<std::pair<Index, Index>> kernel_pair(const FiniteMap& e) {
  std::vector<std::pair<Index, Index>> pairs;
  for (Index h1 = 0; h1 < e.domain.size(); h1++)
    for (Index h2 = 0; h2 < e.domain.size(); h2++)
      if (e.image[h1] == e.image[h2]) pairs.push_back({h1, h2});
  return pairs;
}

// Graph relation Γ(f) = {(x, f(x)) : x ∈ dom f} in Rel.
inline FiniteRelation graph_of(const FiniteMap& f) {
  FiniteRelation R{"Γ(" + f.name + ")", f.domain, f.codomain, std::vector<std::vector<char>>(f.domain.size(), std::vector<char>(f.codomain.size(), 0))};
  for (Index x = 0; x < f.domain.size(); x++) R.matrix[x][f.image[x]] = 1;
  return R;
}

// Relational composition R₂ ∘ R₁ : X ↛ Z where (x, z) ∈ R₂ ∘ R₁ ⇔ ∃ y, (x, y) ∈ R₁ ∧ (y, z) ∈ R₂.
inline FiniteRelation compose_rel(const FiniteRelation& R2, const FiniteRelation& R1, std::string name = {}) {
  FiniteRelation out{name.empty() ? (R2.name + " ∘ " + R1.name) : std::move(name),
                     R1.domain,
                     R2.codomain,
                     std::vector<std::vector<char>>(R1.domain.size(), std::vector<char>(R2.codomain.size(), 0))};
  for (Index x = 0; x < R1.domain.size(); x++)
    for (Index y = 0; y < R1.codomain.size(); y++) {
      if (!R1.matrix[x][y]) continue;
      for (Index z = 0; z < R2.codomain.size(); z++)
        if (R2.matrix[y][z]) out.matrix[x][z] = 1;
    }
  return out;
}

inline FiniteRelation converse(const FiniteRelation& R) {
  FiniteRelation out{R.name + "†", R.codomain, R.domain, std::vector<std::vector<char>>(R.codomain.size(), std::vector<char>(R.domain.size(), 0))};
  for (Index x = 0; x < R.domain.size(); x++)
    for (Index y = 0; y < R.codomain.size(); y++) out.matrix[y][x] = R.matrix[x][y];
  return out;
}

inline FiniteRelation intersect_rel(const FiniteRelation& A, const FiniteRelation& B, std::string name = {}) {
  FiniteRelation out{name.empty() ? (A.name + " ∩ " + B.name) : std::move(name),
                     A.domain,
                     A.codomain,
                     std::vector<std::vector<char>>(A.domain.size(), std::vector<char>(A.codomain.size(), 0))};
  for (Index x = 0; x < A.domain.size(); x++)
    for (Index y = 0; y < A.codomain.size(); y++) out.matrix[x][y] = (A.matrix[x][y] && B.matrix[x][y]) ? 1 : 0;
  return out;
}

inline Verdict relation_subset(const FiniteRelation& lhs, const FiniteRelation& rhs, std::string claim = {}) {
  if (claim.empty()) claim = lhs.name + " ⊆ " + rhs.name;
  if (lhs.domain.size() != rhs.domain.size() || lhs.codomain.size() != rhs.codomain.size()) {
    return Verdict::no(claim, "relations do not share domain and codomain sizes");
  }
  std::size_t examined = 0;
  for (Index x = 0; x < lhs.domain.size(); x++)
    for (Index y = 0; y < lhs.codomain.size(); y++) {
      examined++;
      if (lhs.matrix[x][y] && !rhs.matrix[x][y]) {
        return Verdict::no(claim, "pair (" + lhs.domain.label(x) + ", " + lhs.codomain.label(y) + ") lies in " + lhs.name + " but not in " + rhs.name, examined)
            .with("at", "(" + lhs.domain.label(x) + ", " + lhs.codomain.label(y) + ")");
      }
    }
  return Verdict::yes(claim, "every pair of " + lhs.name + " lies in " + rhs.name, examined);
}

inline Verdict relations_equal(const FiniteRelation& lhs, const FiniteRelation& rhs, std::string claim = {}) {
  if (claim.empty()) claim = lhs.name + " = " + rhs.name;
  auto a = relation_subset(lhs, rhs, claim);
  if (!a.holds()) return a;
  auto b = relation_subset(rhs, lhs, claim);
  if (!b.holds()) return b;
  return Verdict::yes(claim, "relations contain identical pairs", a.examined + b.examined);
}

// ---- 1. Feature Recoverability and Judgment Sufficiency (q = d ∘ e, j = π ∘ q) --------------------------------------------

struct FactorizationResult {
  Verdict verdict;
  std::optional<FiniteMap> factor;
  std::optional<std::pair<Index, Index>> counterexample;
};

// Decide whether there exists a unique factor d : S → R such that target = d ∘ base (requiring base to be surjective onto S).
inline FactorizationResult verify_factorization(const FiniteMap& base, const FiniteMap& target, std::string factor_name = "d") {
  const std::string claim = target.name + " factors uniquely through " + base.name + " (" + target.name + " = " + factor_name + " ∘ " + base.name + ")";
  if (auto v = validate_map(base); !v.holds()) return {v, std::nullopt, std::nullopt};
  if (auto v = validate_map(target); !v.holds()) return {v, std::nullopt, std::nullopt};
  if (base.domain.size() != target.domain.size()) {
    return {Verdict::no(claim, "base and target maps do not share the same domain"), std::nullopt, std::nullopt};
  }
  if (auto surj = is_surjective(base); !surj.holds()) {
    return {Verdict::no(claim, base.name + " is not surjective onto " + base.codomain.name + " (" + surj.reason + ")").with("missing", std::string(surj.piece("missing"))),
            std::nullopt, std::nullopt};
  }

  // Kernel-pair check: e(h₁) = e(h₂) ⇒ q(h₁) = q(h₂).
  std::vector<Index> factor_img(base.codomain.size(), none);
  std::vector<Index> witness_preimage(base.codomain.size(), none);
  std::size_t examined = 0;
  for (Index h = 0; h < base.domain.size(); h++) {
    examined++;
    const Index s = base.image[h];
    const Index r = target.image[h];
    if (factor_img[s] == none) {
      factor_img[s] = r;
      witness_preimage[s] = h;
    } else if (factor_img[s] != r) {
      const Index h1 = witness_preimage[s];
      auto v = Verdict::no(claim,
                           base.name + "(" + base.domain.label(h1) + ") = " + base.name + "(" + base.domain.label(h) + ") = " + base.codomain.label(s) +
                               ", yet " + target.name + "(" + base.domain.label(h1) + ") = " + target.codomain.label(factor_img[s]) +
                               " ≠ " + target.codomain.label(r) + " = " + target.name + "(" + base.domain.label(h) + ")",
                           examined)
                   .with("h1", base.domain.label(h1))
                   .with("h2", base.domain.label(h))
                   .with("merged_at", base.codomain.label(s))
                   .with("left", target.codomain.label(factor_img[s]))
                   .with("right", target.codomain.label(r));
      return {std::move(v), std::nullopt, std::make_pair(h1, h)};
    }
  }

  // Independent verification of the constructed factor (Invariant 5).
  FiniteMap d{std::move(factor_name), base.codomain, target.codomain, std::move(factor_img)};
  const auto check_eq = maps_equal(compose(d, base), target, claim);
  if (!check_eq.holds()) return {check_eq, std::nullopt, std::nullopt};

  auto ok = Verdict::yes(claim, "kernel pair respects " + target.name + "; unique factor " + d.name + " constructed and independently verified", examined + check_eq.examined)
                .with("factor", d.name);
  return {std::move(ok), std::move(d), std::nullopt};
}

inline FactorizationResult verify_recoverability(const FiniteMap& e, const FiniteMap& q) {
  return verify_factorization(e, q, "d");
}

inline FactorizationResult verify_sufficiency(const FiniteMap& q, const FiniteMap& j) {
  return verify_factorization(q, j, "π");
}

struct EndToEndResult {
  Verdict verdict;
  FactorizationResult recoverability;
  FactorizationResult sufficiency;
};

// Verify j = π ∘ d ∘ e by checking feature recoverability and judgment sufficiency separately, then verifying the composite.
inline EndToEndResult verify_end_to_end(const FiniteMap& e, const FiniteMap& q, const FiniteMap& j) {
  auto rec = verify_recoverability(e, q);
  auto suf = verify_sufficiency(q, j);
  const std::string claim = j.name + " = π ∘ d ∘ " + e.name + " through " + q.name;
  if (!rec.verdict.holds()) {
    auto v = Verdict::no(claim, "feature recoverability fails: " + rec.verdict.reason, rec.verdict.examined);
    for (const auto& ev : rec.verdict.evidence) v.with(ev.role, ev.value);
    return {std::move(v), std::move(rec), std::move(suf)};
  }
  if (!suf.verdict.holds()) {
    auto v = Verdict::no(claim, "judgment sufficiency fails: " + suf.verdict.reason, rec.verdict.examined + suf.verdict.examined);
    for (const auto& ev : suf.verdict.evidence) v.with(ev.role, ev.value);
    return {std::move(v), std::move(rec), std::move(suf)};
  }
  const auto composite = compose(*suf.factor, compose(*rec.factor, e));
  auto eq = maps_equal(composite, j, claim);
  if (!eq.holds()) return {std::move(eq), std::move(rec), std::move(suf)};
  return {Verdict::yes(claim, "both recoverability and sufficiency hold, and π ∘ d ∘ e = j verified elementwise",
                       rec.verdict.examined + suf.verdict.examined + eq.examined),
          std::move(rec), std::move(suf)};
}

// ---- 2. Contextual Naturality of Factorization (Theorem 2.3 / Eq. 8) ------------------------------------------------------

struct ContextualFactorizationResult {
  Verdict verdict;
  std::optional<sets::Family> factor;  // natural transformation π : R ⇒ A
};

inline ContextualFactorizationResult verify_contextual_factorization(
    const Category& C,
    const sets::Copresheaf& H,
    const sets::Copresheaf& R,
    const sets::Copresheaf& A,
    const sets::Family& q,
    const sets::Family& j) {
  const std::string claim = "contextual factorisation π : " + R.name + " ⇒ " + A.name + " with j = π ∘ q";
  if (auto v = finite::validate(C); !v.holds()) return {v, std::nullopt};
  if (auto v = sets::verify(C, H); !v.holds()) return {v, std::nullopt};
  if (auto v = sets::verify(C, R); !v.holds()) return {v, std::nullopt};
  if (auto v = sets::verify(C, A); !v.holds()) return {v, std::nullopt};
  if (auto v = sets::natural(C, H, R, q); !v.holds()) return {Verdict::no(claim, "q is not natural: " + v.reason), std::nullopt};
  if (auto v = sets::natural(C, H, A, j); !v.holds()) return {Verdict::no(claim, "j is not natural: " + v.reason), std::nullopt};

  sets::Family pi(C.objects.size());
  std::size_t examined = 0;
  for (Index c = 0; c < C.objects.size(); c++) {
    const FiniteSet Hc{H.name + "(" + C.objects[c] + ")", H.elements[c]};
    const FiniteSet Rc{R.name + "(" + C.objects[c] + ")", R.elements[c]};
    const FiniteSet Ac{A.name + "(" + C.objects[c] + ")", A.elements[c]};
    const FiniteMap qc{"q_" + C.objects[c], Hc, Rc, q[c]};
    const FiniteMap jc{"j_" + C.objects[c], Hc, Ac, j[c]};
    const auto fac = verify_factorization(qc, jc, "π_" + C.objects[c]);
    examined += fac.verdict.examined;
    if (!fac.verdict.holds()) {
      auto v = Verdict::no(claim, "componentwise factorisation fails at context " + C.objects[c] + ": " + fac.verdict.reason, examined)
                   .with("context", C.objects[c]);
      for (const auto& ev : fac.verdict.evidence) v.with(ev.role, ev.value);
      return {std::move(v), std::nullopt};
    }
    pi[c] = fac.factor->image;
  }

  // Independently verify naturality of π : R ⇒ A across every context morphism u : c → c'.
  const auto nat = sets::natural(C, R, A, pi);
  if (!nat.holds()) return {nat, std::nullopt};
  return {Verdict::yes(claim, "unique componentwise factor π verified natural across all " + kernel::count(C.size(), "context arrow"), examined + nat.examined),
          std::move(pi)};
}

// ---- 3. Update Commutation, Relational Soundness, and Trajectory Realisability --------------------------------------------

struct UpdateResult {
  Verdict verdict;
  std::optional<FiniteMap> represented_update;
  std::optional<std::pair<Index, Index>> counterexample;
};

// Decide whether there exists unique T̄ : R → R such that q ∘ T = T̄ ∘ q (for surjective q : H → R).
inline UpdateResult verify_update_commutation(const FiniteMap& q, const FiniteMap& T, std::string bar_name = "T̄") {
  const std::string claim = "update commutation " + q.name + " ∘ " + T.name + " = " + bar_name + " ∘ " + q.name;
  if (auto v = validate_map(T); !v.holds()) return {v, std::nullopt, std::nullopt};
  if (T.domain.size() != q.domain.size() || T.codomain.size() != q.domain.size()) {
    return {Verdict::no(claim, T.name + " must be an endomap on the domain of " + q.name), std::nullopt, std::nullopt};
  }
  const FiniteMap qT = compose(q, T, q.name + " ∘ " + T.name);
  auto fac = verify_factorization(q, qT, std::move(bar_name));
  if (!fac.verdict.holds()) {
    auto v = Verdict::no(claim, "no deterministic " + bar_name + " makes the update square commute: " + fac.verdict.reason, fac.verdict.examined);
    for (const auto& ev : fac.verdict.evidence) v.with(ev.role, ev.value);
    return {std::move(v), std::nullopt, fac.counterexample};
  }
  return {Verdict::yes(claim, "unique represented update " + fac.factor->name + " makes the square commute", fac.verdict.examined).with("update", fac.factor->name),
          std::move(fac.factor), std::nullopt};
}

// Verify multi-step judgment preservation J ∘ T_n ∘ … ∘ T_1 = π ∘ T̄_n ∘ … ∘ T̄_1 ∘ q (Eq. 6).
inline Verdict verify_update_sequence(
    const FiniteMap& q,
    const FiniteMap& j,
    const FiniteMap& pi,
    const std::vector<FiniteMap>& concrete_steps,
    const std::vector<FiniteMap>& abstract_steps) {
  const std::string claim = "multi-step judgment preservation over " + kernel::count(concrete_steps.size(), "update");
  if (concrete_steps.size() != abstract_steps.size()) return Verdict::no(claim, "concrete and abstract step counts differ");
  if (auto v = maps_equal(compose(pi, q), j, "base sufficiency π ∘ q = j"); !v.holds()) return v;

  std::size_t examined = q.domain.size();
  for (std::size_t k = 0; k < concrete_steps.size(); k++) {
    const auto sq = maps_equal(compose(q, concrete_steps[k]), compose(abstract_steps[k], q), "step " + std::to_string(k) + " square");
    examined += sq.examined;
    if (!sq.holds()) return sq;
  }

  // Independent direct check on composed trajectories from every h ∈ H.
  for (Index h = 0; h < q.domain.size(); h++) {
    Index hc = h;
    Index ra = q.image[h];
    for (std::size_t k = 0; k < concrete_steps.size(); k++) {
      hc = concrete_steps[k].image[hc];
      ra = abstract_steps[k].image[ra];
    }
    examined++;
    if (j.image[hc] != pi.image[ra]) {
      return Verdict::no(claim, "composed judgment differs at initial history " + q.domain.label(h), examined).with("at", q.domain.label(h));
    }
  }
  return Verdict::yes(claim, "all step squares commute and composed judgments agree at every initial history", examined);
}

// Minimal sound abstract relation T̄_min = {(q(h), q(T(h))) : h ∈ H} ⊆ R × R.
inline FiniteRelation minimal_relational_update(const FiniteMap& q, const FiniteMap& T, std::string name = "T̄_min") {
  FiniteRelation R{std::move(name), q.codomain, q.codomain,
                   std::vector<std::vector<char>>(q.codomain.size(), std::vector<char>(q.codomain.size(), 0))};
  for (Index h = 0; h < q.domain.size(); h++) {
    R.matrix[q.image[h]][q.image[T.image[h]]] = 1;
  }
  return R;
}

// Verify relational soundness q ∘ T ⊆ T̄ ∘ q (in Rel) and report whether T̄ is also exact (T̄ = T̄_min).
inline Verdict verify_relational_soundness(const FiniteMap& q, const FiniteMap& T, const FiniteRelation& T_bar) {
  const std::string claim = "relational soundness " + q.name + " ∘ " + T.name + " ⊆ " + T_bar.name + " ∘ " + q.name;
  if (auto v = validate_map(q); !v.holds()) return v;
  if (auto v = validate_map(T); !v.holds()) return v;
  if (auto v = validate_relation(T_bar); !v.holds()) return v;
  const auto lhs = compose_rel(graph_of(q), graph_of(T), q.name + " ∘ " + T.name);
  const auto rhs = compose_rel(T_bar, graph_of(q), T_bar.name + " ∘ " + q.name);
  auto sub = relation_subset(lhs, rhs, claim);
  if (!sub.holds()) return sub;
  const auto tmin = minimal_relational_update(q, T);
  const bool exact = relations_equal(T_bar, tmin).holds();
  return Verdict::yes(claim, exact ? "sound and exact (equals minimal induced relation)" : "sound over-approximation of concrete transitions", sub.examined)
      .with("exact", exact ? "yes" : "no");
}

struct TrajectoryResult {
  Verdict verdict;
  std::vector<Index> spurious_trajectory;  // empty if every abstract path up to max_steps is realisable
};

// Decide whether every abstract path r₀ → r₁ → … → r_k (1 ≤ k ≤ max_steps) allowed by T̄ is realised by some concrete
// trajectory h₀ → T(h₀) → … → T^k(h₀) with q(T^i(h₀)) = r_i. Returns the shortest spurious path if one exists.
inline TrajectoryResult check_trajectory_realizability(
    const FiniteMap& q,
    const FiniteMap& T,
    const FiniteRelation& T_bar,
    std::size_t max_steps) {
  const std::string claim = "abstract trajectories of " + T_bar.name + " up to length " + std::to_string(max_steps) + " are concretely realisable";
  if (auto v = validate_map(q); !v.holds()) return {v, {}};
  if (auto v = validate_map(T); !v.holds()) return {v, {}};
  if (auto v = validate_relation(T_bar); !v.holds()) return {v, {}};

  const std::size_t nH = q.domain.size();
  const std::size_t nR = q.codomain.size();

  // Independent checker: does ANY concrete h₀ ∈ H realise the given abstract path?
  auto is_realized_by_concrete = [&](const std::vector<Index>& path) -> bool {
    for (Index h0 = 0; h0 < nH; h0++) {
      Index hc = h0;
      bool match = true;
      for (std::size_t i = 0; i < path.size(); i++) {
        if (q.image[hc] != path[i]) {
          match = false;
          break;
        }
        if (i + 1 < path.size()) hc = T.image[hc];
      }
      if (match) return true;
    }
    return false;
  };

  auto format_path = [&](const std::vector<Index>& path) -> std::string {
    std::string s;
    for (std::size_t i = 0; i < path.size(); i++) {
      if (i) s += " → ";
      s += q.codomain.label(path[i]);
    }
    return s;
  };

  // BFS by path length, tracking the set of concrete states reachable along each abstract prefix.
  struct Node {
    std::vector<Index> path;
    std::vector<Index> active_concrete;
  };
  std::deque<Node> queue;
  std::size_t examined = 0;

  for (Index r0 = 0; r0 < nR; r0++) {
    std::vector<Index> init;
    for (Index h = 0; h < nH; h++)
      if (q.image[h] == r0) init.push_back(h);
    examined++;
    if (init.empty()) {
      // Unreachable abstract state already fails at length 0 if it participates in any transition.
      for (Index r1 = 0; r1 < nR; r1++) {
        if (T_bar.holds(r0, r1)) {
          std::vector<Index> bad = {r0, r1};
          if (!is_realized_by_concrete(bad)) {
            return {Verdict::no(claim, "spurious abstract trajectory " + format_path(bad) + " has no concrete realisation", examined).with("spurious", format_path(bad)),
                    std::move(bad)};
          }
        }
      }
      continue;
    }
    queue.push_back({{r0}, std::move(init)});
  }

  while (!queue.empty()) {
    Node cur = std::move(queue.front());
    queue.pop_front();
    if (cur.path.size() - 1 >= max_steps) continue;
    const Index last_r = cur.path.back();
    for (Index next_r = 0; next_r < nR; next_r++) {
      if (!T_bar.holds(last_r, next_r)) continue;
      std::vector<Index> next_concrete;
      for (Index hc : cur.active_concrete) {
        const Index hn = T.image[hc];
        if (q.image[hn] == next_r) next_concrete.push_back(hn);
      }
      std::sort(next_concrete.begin(), next_concrete.end());
      next_concrete.erase(std::unique(next_concrete.begin(), next_concrete.end()), next_concrete.end());
      auto next_path = cur.path;
      next_path.push_back(next_r);
      examined++;
      if (next_concrete.empty()) {
        // Independently confirm against all h₀ ∈ H (Invariant 5).
        if (!is_realized_by_concrete(next_path)) {
          const std::string pretty = format_path(next_path);
          return {Verdict::no(claim, "spurious abstract trajectory " + pretty + " has no concrete realisation", examined)
                      .with("spurious", pretty)
                      .with("length", std::to_string(next_path.size() - 1)),
                  std::move(next_path)};
        }
      } else {
        queue.push_back({std::move(next_path), std::move(next_concrete)});
      }
    }
  }

  return {Verdict::yes(claim, "every abstract trajectory up to length " + std::to_string(max_steps) + " is concretely realisable", examined), {}};
}

}  // namespace kategoria::factorization
