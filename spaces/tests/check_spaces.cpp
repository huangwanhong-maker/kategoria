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

  return s.done();
}
