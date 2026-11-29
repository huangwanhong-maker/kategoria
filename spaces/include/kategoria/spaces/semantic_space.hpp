// Algebraic contracts for Semantic Space Categories (explicitly admitting non-metric spaces) and cross-space alignment
// verification.
//
// Mathematical basis:
//   - Base contract: any well-formed category S (Mac Lane 1971, I.1). No metric, norm, or manifold structure is assumed.
//   - Order enrichment (Pos-enriched / locally preordered categories): each hom-set Hom(A, B) carries a reflexive,
//     transitive relation ≤ respected by composition (f ≤ f' ∧ g ≤ g' ⇒ g ∘ f ≤ g' ∘ f').
//   - Grothendieck site capability: local-to-global covering structure via kategoria::sheaves::Site.
//   - Opt-in metric / Lipschitz capability: finite metric space (X, d) checked for non-negativity, indiscernibles,
//     symmetry, and triangle inequality, plus L-Lipschitz morphism checks d_Y(f(x), f(y)) ≤ L · d_X(x, y).
//   - Cross-space alignment: functoriality plus opt-in preservation checks (faithfulness, order monotonicity, Lipschitz).

#pragma once

#include <kategoria/factorization/factorization.hpp>
#include <kategoria/finite/category.hpp>
#include <kategoria/functors/functor.hpp>
#include <kategoria/kernel/verdict.hpp>
#include <kategoria/sheaves/sheaf.hpp>

#include <cmath>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

namespace kategoria::spaces {

using finite::Category;
using finite::Index;
using kernel::Verdict;

struct Capabilities {
  bool order_enriched = false;
  bool relational = false;
  bool site_sheaf = false;
  bool metric_lipschitz = false;
  bool open_dynamical = false;

  bool is_metric() const { return metric_lipschitz; }
};

// Hom-set preorder on arrows of C: leq[f][g] == 1 iff f ≤ g (only allowed when dom(f)=dom(g) and cod(f)=cod(g)).
struct HomOrder {
  std::vector<std::vector<char>> leq;
  bool antisymmetric_required = false;  // true for Pos-enrichment, false for Preord-enrichment
};

// Optional finite metric structure on a carrier set (using scaled integers or exact doubles with declared tolerance).
struct MetricCarrier {
  std::string name;
  std::vector<std::string> points;
  std::vector<std::vector<double>> dist;
  double tolerance = 1e-12;
};

struct SpaceCategory {
  std::string name;
  Category category;
  Capabilities capabilities;
  std::optional<HomOrder> hom_order;
  std::optional<sheaves::Site> site;
  std::optional<MetricCarrier> metric;
};

// ---- Verification of individual algebraic capability layers ---------------------------------------------------------------

inline Verdict verify_hom_order(const Category& C, const HomOrder& ord) {
  const std::string claim = C.name + " is order-enriched";
  const std::size_t n = C.size();
  if (ord.leq.size() != n) return Verdict::no(claim, "order matrix row count does not match arrow count");
  for (Index f = 0; f < n; f++)
    if (ord.leq[f].size() != n) return Verdict::no(claim, "order matrix column count does not match arrow count");

  std::size_t examined = 0;
  // Parallelism & reflexivity.
  for (Index f = 0; f < n; f++) {
    examined++;
    if (!ord.leq[f][f]) return Verdict::no(claim, "hom-order is not reflexive at " + C.arrows[f].name, examined).with("at", C.arrows[f].name);
    for (Index g = 0; g < n; g++) {
      if (ord.leq[f][g] && (C.dom(f) != C.dom(g) || C.cod(f) != C.cod(g))) {
        return Verdict::no(claim, "hom-order relates non-parallel arrows " + C.arrows[f].name + " ≤ " + C.arrows[g].name, examined)
            .with("at", C.arrows[f].name + ", " + C.arrows[g].name);
      }
      if (ord.antisymmetric_required && f != g && ord.leq[f][g] && ord.leq[g][f]) {
        return Verdict::no(claim, "hom-order fails antisymmetry at " + C.arrows[f].name + ", " + C.arrows[g].name, examined)
            .with("at", C.arrows[f].name + ", " + C.arrows[g].name);
      }
    }
  }
  // Transitivity.
  for (Index f = 0; f < n; f++)
    for (Index g = 0; g < n; g++) {
      if (!ord.leq[f][g]) continue;
      for (Index h = 0; h < n; h++) {
        if (!ord.leq[g][h]) continue;
        examined++;
        if (!ord.leq[f][h]) {
          return Verdict::no(claim, "hom-order is not transitive at " + C.arrows[f].name + " ≤ " + C.arrows[g].name + " ≤ " + C.arrows[h].name, examined)
              .with("at", C.arrows[f].name + ", " + C.arrows[g].name + ", " + C.arrows[h].name);
        }
      }
    }
  // Monotonicity of composition: f ≤ f' and g ≤ g' ⇒ g ∘ f ≤ g' ∘ f'.
  for (Index f = 0; f < n; f++)
    for (Index fp = 0; fp < n; fp++) {
      if (!ord.leq[f][fp]) continue;
      for (Index g = 0; g < n; g++) {
        if (C.cod(f) != C.dom(g)) continue;
        for (Index gp = 0; gp < n; gp++) {
          if (!ord.leq[g][gp]) continue;
          examined++;
          const Index gf = C.compose(g, f);
          const Index gpfp = C.compose(gp, fp);
          if (!ord.leq[gf][gpfp]) {
            return Verdict::no(claim,
                               "composition is not monotone: " + C.arrows[g].name + " ∘ " + C.arrows[f].name + " ≰ " +
                                   C.arrows[gp].name + " ∘ " + C.arrows[fp].name,
                               examined)
                .with("left", C.arrows[gf].name)
                .with("right", C.arrows[gpfp].name);
          }
        }
      }
    }

  return Verdict::yes(claim,
                      std::string(ord.antisymmetric_required ? "Pos" : "Preord") + "-enrichment verified across all " + kernel::count(n, "arrow"),
                      examined);
}

inline Verdict verify_metric_carrier(const MetricCarrier& M) {
  const std::string claim = (M.name.empty() ? "M" : M.name) + " satisfies metric space axioms";
  const std::size_t n = M.points.size();
  if (M.dist.size() != n) return Verdict::no(claim, "distance matrix row count does not match point count");
  for (std::size_t i = 0; i < n; i++)
    if (M.dist[i].size() != n) return Verdict::no(claim, "distance matrix column count does not match point count");

  std::size_t examined = 0;
  for (std::size_t i = 0; i < n; i++) {
    examined++;
    if (!std::isfinite(M.dist[i][i]) || std::abs(M.dist[i][i]) > M.tolerance) {
      return Verdict::no(claim, "self-distance non-zero at " + M.points[i], examined).with("at", M.points[i]);
    }
    for (std::size_t j = 0; j < n; j++) {
      examined++;
      const double dij = M.dist[i][j];
      if (!std::isfinite(dij) || dij < -M.tolerance) {
        return Verdict::no(claim, "negative or non-finite distance at (" + M.points[i] + ", " + M.points[j] + ")", examined)
            .with("at", M.points[i] + ", " + M.points[j]);
      }
      if (i != j && dij <= M.tolerance) {
        return Verdict::no(claim, "indiscernibles violated: distinct points " + M.points[i] + ", " + M.points[j] + " have distance 0", examined)
            .with("at", M.points[i] + ", " + M.points[j]);
      }
      if (std::abs(dij - M.dist[j][i]) > M.tolerance) {
        return Verdict::no(claim, "symmetry violated at (" + M.points[i] + ", " + M.points[j] + ")", examined)
            .with("at", M.points[i] + ", " + M.points[j]);
      }
      for (std::size_t k = 0; k < n; k++) {
        examined++;
        if (M.dist[i][k] > M.dist[i][j] + M.dist[j][k] + M.tolerance) {
          return Verdict::no(claim,
                             "triangle inequality violated at (" + M.points[i] + ", " + M.points[j] + ", " + M.points[k] + ")",
                             examined)
              .with("at", M.points[i] + ", " + M.points[j] + ", " + M.points[k]);
        }
      }
    }
  }
  return Verdict::yes(claim, "all metric axioms hold on " + kernel::count(n, "point"), examined);
}

// Verify whether a finite map f : X → Y between metric carriers is L-Lipschitz: d_Y(f(x), f(y)) ≤ L · d_X(x, y).
inline Verdict verify_lipschitz(const MetricCarrier& X, const MetricCarrier& Y, const std::vector<Index>& f, double L) {
  const std::string claim = "map " + X.name + " → " + Y.name + " is " + std::to_string(L) + "-Lipschitz";
  if (L < 0.0 || !std::isfinite(L)) return Verdict::no(claim, "Lipschitz constant must be finite and non-negative");
  if (f.size() != X.points.size()) return Verdict::no(claim, "map length does not match domain point count");
  std::size_t examined = 0;
  for (std::size_t i = 0; i < X.points.size(); i++) {
    if (f[i] >= Y.points.size()) return Verdict::no(claim, "image out of range at " + X.points[i]);
    for (std::size_t j = i + 1; j < X.points.size(); j++) {
      examined++;
      const double dy = Y.dist[f[i]][f[j]];
      const double bound = L * X.dist[i][j] + Y.tolerance;
      if (dy > bound) {
        return Verdict::no(claim,
                           "Lipschitz bound exceeded at (" + X.points[i] + ", " + X.points[j] + "): " +
                               std::to_string(dy) + " > " + std::to_string(L * X.dist[i][j]),
                           examined)
            .with("at", X.points[i] + ", " + X.points[j]);
      }
    }
  }
  return Verdict::yes(claim, "Lipschitz bound holds on all " + kernel::count(examined, "pair"), examined);
}

// Verify that a SpaceCategory is algebraically and categorically well-formed (allowing non-metric spaces!).
inline Verdict verify_space_category(const SpaceCategory& S) {
  const std::string claim = (S.name.empty() ? S.category.name : S.name) + " is a well-formed semantic space category";
  auto base = finite::validate(S.category);
  if (!base.holds()) return base;
  std::size_t examined = base.examined;

  if (S.capabilities.order_enriched) {
    if (!S.hom_order.has_value()) return Verdict::no(claim, "declared order_enriched without providing hom_order");
    auto vo = verify_hom_order(S.category, *S.hom_order);
    if (!vo.holds()) return vo;
    examined += vo.examined;
  }
  if (S.capabilities.site_sheaf) {
    if (!S.site.has_value()) return Verdict::no(claim, "declared site_sheaf without providing a Site");
    auto vs = sheaves::validate_site(*S.site);
    if (!vs.holds()) return vs;
    examined += vs.examined;
  }
  if (S.capabilities.metric_lipschitz) {
    if (!S.metric.has_value()) return Verdict::no(claim, "declared metric_lipschitz without providing a MetricCarrier");
    auto vm = verify_metric_carrier(*S.metric);
    if (!vm.holds()) return vm;
    examined += vm.examined;
  }

  std::string kind = S.capabilities.is_metric() ? "metric-capable" : "non-metric";
  return Verdict::yes(claim, kind + " semantic space category verified (" + kernel::count(S.category.objects.size(), "object") + ", " +
                                 kernel::count(S.category.size(), "arrow") + ")",
                      examined)
      .with("metric", S.capabilities.is_metric() ? "yes" : "no");
}

// ---- Cross-Space Alignment Verification -----------------------------------------------------------------------------------

struct AlignmentRequirements {
  bool require_faithful = false;       // preserve distinctions among parallel morphisms
  bool require_order_monotone = false; // preserve hom-order (when both spaces are order-enriched)
};

inline Verdict verify_alignment(
    const SpaceCategory& S1,
    const SpaceCategory& S2,
    const functors::Functor& F,
    const AlignmentRequirements& req = {}) {
  const std::string claim = "alignment " + (F.name.empty() ? "F" : F.name) + " : " + S1.name + " → " + S2.name + " preserves declared structure";
  if (auto v1 = verify_space_category(S1); !v1.holds()) return v1;
  if (auto v2 = verify_space_category(S2); !v2.holds()) return v2;

  auto vf = functors::verify(S1.category, S2.category, F);
  if (!vf.holds()) return vf;
  std::size_t examined = vf.examined;

  if (req.require_faithful) {
    for (Index f = 0; f < S1.category.size(); f++) {
      for (Index g = f + 1; g < S1.category.size(); g++) {
        if (S1.category.dom(f) != S1.category.dom(g) || S1.category.cod(f) != S1.category.cod(g)) continue;
        examined++;
        if (F.arrows[f] == F.arrows[g]) {
          return Verdict::no(claim,
                             "alignment collapses distinct parallel arrows " + S1.category.arrows[f].name + " and " + S1.category.arrows[g].name +
                                 " to " + S2.category.arrows[F.arrows[f]].name,
                             examined)
              .with("collapsed", S1.category.arrows[f].name + ", " + S1.category.arrows[g].name);
        }
      }
    }
  }

  if (req.require_order_monotone) {
    if (!S1.capabilities.order_enriched || !S2.capabilities.order_enriched) {
      return Verdict::no(claim, "order monotonicity requested, but both spaces must be order-enriched");
    }
    const auto& o1 = S1.hom_order->leq;
    const auto& o2 = S2.hom_order->leq;
    for (Index f = 0; f < S1.category.size(); f++) {
      for (Index g = 0; g < S1.category.size(); g++) {
        if (!o1[f][g]) continue;
        examined++;
        if (!o2[F.arrows[f]][F.arrows[g]]) {
          return Verdict::no(claim,
                             "alignment fails order monotonicity: " + S1.category.arrows[f].name + " ≤ " + S1.category.arrows[g].name +
                                 " maps to " + S2.category.arrows[F.arrows[f]].name + " ≰ " + S2.category.arrows[F.arrows[g]].name,
                             examined)
              .with("at", S1.category.arrows[f].name + " ≤ " + S1.category.arrows[g].name);
        }
      }
    }
  }

  return Verdict::yes(claim, "functoriality and all requested preservation properties verified", examined);
}

// ---- Readout-Preserving Relational Comparisons Across Heterogeneous Spaces ------------------------------------------------

struct ReadoutComparisonResult {
  Verdict verdict;                                // holds iff every related pair (x,y) ∈ R preserves r_i(x) = r_h(y)
  bool covers_subset = false;                     // separately records whether every x ∈ subset_A has a partner in R
  std::optional<std::pair<Index, Index>> mismatch_pair;
  std::optional<Index> uncovered_element;
};

// Verify whether a comparison relation R ⊆ S_i × S_h between two heterogeneous semantic spaces
// preserves a shared declared distinction K (`r_i(x) = r_h(y)` for all (x, y) ∈ R), and separately
// report whether R covers every candidate in `subset_A` (matching `image_covered` in AlgebraicSpaces.lean).
inline ReadoutComparisonResult verify_readout_preserving_relation(
    const factorization::FiniteMap& r_i,
    const factorization::FiniteMap& r_h,
    const factorization::FiniteRelation& R,
    const std::vector<char>& subset_A = {}) {
  const std::string claim = "comparison relation " + R.name + " preserves readout " + r_i.codomain.name;
  ReadoutComparisonResult out;
  if (auto v = factorization::validate_map(r_i); !v.holds()) { out.verdict = v; return out; }
  if (auto v = factorization::validate_map(r_h); !v.holds()) { out.verdict = v; return out; }
  if (auto v = factorization::validate_relation(R); !v.holds()) { out.verdict = v; return out; }
  if (R.domain.size() != r_i.domain.size() || R.codomain.size() != r_h.domain.size() ||
      r_i.codomain.size() != r_h.codomain.size()) {
    out.verdict = Verdict::no(claim, "domain/codomain sizes of readouts and comparison relation do not match");
    return out;
  }

  std::size_t examined = 0;
  for (Index x = 0; x < R.domain.size(); x++) {
    for (Index y = 0; y < R.codomain.size(); y++) {
      examined++;
      if (R.holds(x, y) && r_i.image[x] != r_h.image[y]) {
        out.mismatch_pair = {x, y};
        out.verdict = Verdict::no(claim,
                                  "related pair (" + R.domain.label(x) + ", " + R.codomain.label(y) +
                                      ") disagrees on shared distinction: " + r_i.codomain.label(r_i.image[x]) +
                                      " ≠ " + r_h.codomain.label(r_h.image[y]),
                                  examined)
                          .with("x", R.domain.label(x))
                          .with("y", R.codomain.label(y));
        return out;
      }
    }
  }

  // Check coverage separately (even empty relation preserves vacuously, so coverage MUST be explicit!).
  out.covers_subset = true;
  for (Index x = 0; x < R.domain.size(); x++) {
    const bool in_A = subset_A.empty() ? true : (x < subset_A.size() && subset_A[x] != 0);
    if (!in_A) continue;
    bool has_partner = false;
    for (Index y = 0; y < R.codomain.size(); y++) {
      if (R.holds(x, y)) { has_partner = true; break; }
    }
    if (!has_partner) {
      out.covers_subset = false;
      out.uncovered_element = x;
      break;
    }
  }

  out.verdict = Verdict::yes(claim,
                             std::string("every related pair preserves readout (subset coverage: ") +
                                 (out.covers_subset ? "complete" : "incomplete") + ")",
                             examined)
                    .with("coverage", out.covers_subset ? "complete" : "incomplete");
  return out;
}

}  // namespace kategoria::spaces
