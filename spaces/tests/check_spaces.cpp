// Checks of kategoria::spaces: non-metric discrete, order-enriched (Pos/Preord), and site-equipped semantic space
// categories; opt-in metric and Lipschitz verification (including triangle inequality and Lipschitz violations); and
// cross-space alignment verification (faithfulness and order monotonicity).

#include <kategoria/spaces/semantic_space.hpp>

#include <calx/verification/check.hpp>

#include <string>
#include <vector>

using namespace kategoria;
using namespace kategoria::spaces;

int main() {
  calx::verification::Suite s;

  // ---- 1. Non-metric semantic space category: order-enriched category (NO metric!) ---------------------------------------
  {
    // Category with 2 objects A(0), B(1) and two parallel arrows low(2), high(3) : A → B.
    const auto C = finite::assemble(
        "RefinementSpace", {"A", "B"},
        {{"idA", 0, 0}, {"idB", 1, 1}, {"low", 0, 1}, {"high", 0, 1}},
        {0, 1},
        [](Index g, Index f) -> Index { return g <= 1 ? f : g; });

    // Hom-order: identities reflexive, low ≤ high (Pos-enriched).
    HomOrder ord;
    ord.antisymmetric_required = true;
    ord.leq = {
        {1, 0, 0, 0},
        {0, 1, 0, 0},
        {0, 0, 1, 1},  // low ≤ low, low ≤ high
        {0, 0, 0, 1},  // high ≤ high
    };

    SpaceCategory S;
    S.name = "NonMetricPosetSpace";
    S.category = C;
    S.capabilities.order_enriched = true;
    S.hom_order = ord;

    const auto vs = verify_space_category(S);
    s.require("non-metric Pos-enriched semantic space category validates cleanly",
              vs.holds() && vs.piece("metric") == "no");

    // Break antisymmetry: add high ≤ low.
    SpaceCategory S_bad = S;
    S_bad.hom_order->leq[3][2] = 1;
    s.require("antisymmetry violation caught on Pos-enriched space", verify_space_category(S_bad).fails());

    // Alignment test: identity functor preserves faithfulness and order; swapping low <-> high breaks order monotonicity!
    const functors::Functor idF = functors::identity(C);
    s.require("identity alignment preserves faithfulness and order",
              verify_alignment(S, S, idF, {true, true}).holds());

    const functors::Functor flipF{"flip", {0, 1}, {0, 1, 3, 2}};
    s.require("flipping low and high is a valid faithful functor",
              verify_alignment(S, S, flipF, {true, false}).holds());
    s.require("flipping low and high fails order-monotone alignment",
              verify_alignment(S, S, flipF, {true, true}).fails());

    const functors::Functor collapseF{"collapse", {0, 1}, {0, 1, 2, 2}};
    s.require("collapsing low and high fails faithfulness alignment",
              verify_alignment(S, S, collapseF, {true, false}).fails());
  }

  // ---- 2. Opt-in metric & Lipschitz semantic space verification ----------------------------------------------------------
  {
    const MetricCarrier M{
        "EmbeddingSlice",
        {"p0", "p1", "p2"},
        {
            {0.0, 1.0, 2.0},
            {1.0, 0.0, 1.0},
            {2.0, 1.0, 0.0},
        },
        1e-12,
    };
    SpaceCategory MS;
    MS.name = "MetricSpace";
    MS.category = finite::discrete({"p0", "p1", "p2"}, "MetricCarrierCat");
    MS.capabilities.metric_lipschitz = true;
    MS.metric = M;
    s.require("valid finite metric carrier passes metric axioms", verify_space_category(MS).holds());

    // Violate triangle inequality: d(p0, p2) = 5 > d(p0, p1) + d(p1, p2) = 2.
    SpaceCategory MS_bad = MS;
    MS_bad.metric->dist[0][2] = 5.0;
    MS_bad.metric->dist[2][0] = 5.0;
    s.require("triangle inequality violation caught", verify_space_category(MS_bad).fails());

    // Lipschitz check: doubling distances has L = 2 (holds for L=2, fails for L=1.5).
    MetricCarrier Y = M;
    Y.name = "ScaledSlice";
    for (auto& row : Y.dist)
      for (double& v : row) v *= 2.0;
    s.require("2-Lipschitz map passes at L = 2.0", verify_lipschitz(M, Y, {0, 1, 2}, 2.0).holds());
    s.require("2-Lipschitz map fails at L = 1.5", verify_lipschitz(M, Y, {0, 1, 2}, 1.5).fails());
  }

  // ---- 4. Readout-preserving relational comparisons (separating preservation from coverage) -------------------------------
  {
    using namespace kategoria::factorization;
    const FiniteSet Si{"SpaceA", {"a0", "a1"}};
    const FiniteSet Sh{"SpaceB", {"b0", "b1", "b2"}};
    const FiniteSet K{"SharedDistinction", {"deny", "allow"}};
    const FiniteMap ri{"r_A", Si, K, {0, 1}};
    const FiniteMap rh{"r_B", Sh, K, {0, 1, 1}};

    // Pullback-covered relation: a0~b0, a1~b1, a1~b2 (preserves readout AND covers all of SpaceA).
    const FiniteRelation R_cov{"R_cov", Si, Sh, {{1, 0, 0}, {0, 1, 1}}};
    const auto res_cov = verify_readout_preserving_relation(ri, rh, R_cov);
    s.require("covered readout-preserving relation holds with complete coverage",
              res_cov.verdict.holds() && res_cov.covers_subset);

    // Empty relation preserves vacuously, yet coverage is explicitly flagged incomplete!
    const FiniteRelation R_empty{"R_empty", Si, Sh, {{0, 0, 0}, {0, 0, 0}}};
    const auto res_empty = verify_readout_preserving_relation(ri, rh, R_empty);
    s.require("empty relation flags incomplete coverage while preserving vacuously",
              res_empty.verdict.holds() && !res_empty.covers_subset && res_empty.uncovered_element.has_value());

    // Mismatched pair (a0, b1) fails preservation and names the exact pair.
    const FiniteRelation R_bad{"R_bad", Si, Sh, {{0, 1, 0}, {0, 1, 0}}};
    const auto res_bad = verify_readout_preserving_relation(ri, rh, R_bad);
    s.require("mismatched relational pair rejected with counterexample (a0, b1)",
              res_bad.verdict.fails() && res_bad.mismatch_pair.has_value() &&
              res_bad.mismatch_pair->first == 0 && res_bad.mismatch_pair->second == 1);
  }

  return s.done();
}
