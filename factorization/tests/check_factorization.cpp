// Checks of kategoria::factorization: recoverability, judgment sufficiency, end-to-end factorization, contextual
// naturality, deterministic update commutation, multi-step preservation, relational soundness, and spurious trajectory
// detection (including the exact counterexamples from the design record and random brute-force verification).

#include <kategoria/factorization/factorization.hpp>

#include <calx/random/stream.hpp>
#include <calx/verification/check.hpp>

#include <string>
#include <vector>

using namespace kategoria;
using namespace kategoria::factorization;

int main() {
  calx::verification::Suite s;

  // ---- 1. Agreement under coercion: signature alone fails recoverability, enriched record succeeds -----------------------
  {
    const FiniteSet H{"Histories", {"voluntary_sig", "coerced_sig", "no_sig"}};
    const FiniteSet S_poor{"PoorRecord", {"signed", "unsigned"}};
    const FiniteSet R{"Characteristics", {"voluntary", "coerced", "none"}};
    const FiniteSet A{"Judgments", {"valid", "invalid"}};

    const FiniteMap e_poor{"e_poor", H, S_poor, {0, 0, 1}};
    const FiniteMap q{"q", H, R, {0, 1, 2}};
    const FiniteMap j{"j", H, A, {0, 1, 1}};

    const auto rec_fail = verify_recoverability(e_poor, q);
    s.require("signature-only record fails recoverability and names the merged pair",
              rec_fail.verdict.fails() && rec_fail.counterexample.has_value() &&
              rec_fail.counterexample->first == 0 && rec_fail.counterexample->second == 1);

    const auto suf_ok = verify_sufficiency(q, j);
    s.require("voluntary/coerced/none characteristics are sufficient for validity judgment",
              suf_ok.verdict.holds() && suf_ok.factor.has_value() &&
              suf_ok.factor->image == std::vector<Index>({0, 1, 1}));

    const FiniteSet S_rich{"RichRecord", {"signed_free", "signed_threat", "unsigned"}};
    const FiniteMap e_rich{"e_rich", H, S_rich, {0, 1, 2}};
    const auto e2e = verify_end_to_end(e_rich, q, j);
    s.require("enriched record satisfies end-to-end factorization j = π ∘ d ∘ e",
              e2e.verdict.holds() && e2e.recoverability.verdict.holds() && e2e.sufficiency.verdict.holds());
  }

  // ---- 2. The verified 3-state update counterexample (H={a,b,c}, R={0,1}) -----------------------------------------------
  {
    const FiniteSet H{"H", {"a", "b", "c"}};
    const FiniteSet R{"R", {"0", "1"}};
    const FiniteMap q{"q", H, R, {0, 0, 1}};
    const FiniteMap T{"T", H, H, {0, 2, 2}};  // a -> a, b -> c, c -> c

    const auto upd = verify_update_commutation(q, T);
    s.require("three-state counterexample has no deterministic T̄ making q ∘ T = T̄ ∘ q commute",
              upd.verdict.fails() && upd.counterexample.has_value() &&
              upd.counterexample->first == 0 && upd.counterexample->second == 1);

    // Exhaustive brute-force check over all 4 functions R -> R confirms none makes the square commute.
    std::size_t commuting_funcs = 0;
    for (Index f0 = 0; f0 < 2; f0++)
      for (Index f1 = 0; f1 < 2; f1++) {
        FiniteMap cand{"cand", R, R, {f0, f1}};
        if (maps_equal(compose(q, T), compose(cand, q)).holds()) commuting_funcs++;
      }
    s.require("brute force over all 4 maps R → R agrees: zero commute", commuting_funcs == 0);

    // Minimal relational update: 0 -> {0, 1}, 1 -> {1}.
    const auto T_bar = minimal_relational_update(q, T, "T̄_rel");
    const auto sound = verify_relational_soundness(q, T, T_bar);
    s.require("minimal relational update is sound and exact in Rel",
              sound.holds() && sound.piece("exact") == "yes" &&
              T_bar.holds(0, 0) && T_bar.holds(0, 1) && !T_bar.holds(1, 0) && T_bar.holds(1, 1));

    // Trajectory realisability: length 1 passes, length 2 catches the spurious path 0 -> 0 -> 1!
    const auto traj1 = check_trajectory_realizability(q, T, T_bar, 1);
    s.require("length-1 abstract trajectories are all concretely realisable", traj1.verdict.holds());

    const auto traj2 = check_trajectory_realizability(q, T, T_bar, 2);
    s.require("length-2 check catches exact spurious trajectory 0 → 0 → 1",
              traj2.verdict.fails() && traj2.spurious_trajectory == std::vector<Index>({0, 0, 1}) &&
              traj2.verdict.piece("spurious") == "0 → 0 → 1");
  }

  // ---- 3. Commuting updates compose to preserve judgment over multi-step sequences ---------------------------------------
  {
    const FiniteSet H{"H", {"a1", "a2", "b1", "b2"}};
    const FiniteSet R{"R", {"A", "B"}};
    const FiniteSet A{"A", {"ok", "flag"}};
    const FiniteMap q{"q", H, R, {0, 0, 1, 1}};
    const FiniteMap j{"j", H, A, {0, 0, 1, 1}};
    const FiniteMap T1{"T1", H, H, {2, 3, 2, 3}};  // moves A -> B, keeps B -> B
    const FiniteMap T2{"T2", H, H, {1, 0, 0, 1}};  // swaps within A, moves B -> A

    const auto suf = verify_sufficiency(q, j);
    const auto u1 = verify_update_commutation(q, T1, "T̄1");
    const auto u2 = verify_update_commutation(q, T2, "T̄2");
    s.require("both fiber-respecting updates commute deterministically",
              suf.verdict.holds() && u1.verdict.holds() && u2.verdict.holds());

    const auto seq = verify_update_sequence(q, j, *suf.factor, {T1, T2, T1}, {*u1.represented_update, *u2.represented_update, *u1.represented_update});
    s.require("multi-step update composition preserves judgment exactly", seq.holds());

    const auto t1_rel = minimal_relational_update(q, T1, "T̄1_rel");
    const auto traj = check_trajectory_realizability(q, T1, t1_rel, 4);
    s.require("deterministic fiber-respecting update has all trajectories realisable up to length 4", traj.verdict.holds());
  }

  // ---- 4. Contextual naturality of factorization (Theorem 2.3 / Eq. 8) ---------------------------------------------------
  {
    // Category C = arrow (c0 --u--> c1).
    const Category C = finite::chain(2);
    // H(c0) = {h0, h1, h2}, H(c1) = {k0, k1}; H(u): h0->k0, h1->k0, h2->k1.
    const sets::Copresheaf H{"H", {{"h0", "h1", "h2"}, {"k0", "k1"}}, {{0, 1, 2}, {0, 1}, {0, 0, 1}}};
    // R(c0) = {r0, r1}, R(c1) = {s0, s1}; R(u): r0->s0, r1->s1.
    const sets::Copresheaf R{"R", {{"r0", "r1"}, {"s0", "s1"}}, {{0, 1}, {0, 1}, {0, 1}}};
    // A(c0) = {a0, a1}, A(c1) = {b0, b1}; A(u): a0->b0, a1->b1.
    const sets::Copresheaf A{"A", {{"a0", "a1"}, {"b0", "b1"}}, {{0, 1}, {0, 1}, {0, 1}}};

    // q_0: h0,h1 -> r0, h2 -> r1; q_1: k0 -> s0, k1 -> s1 (surjective & natural!).
    const sets::Family q = {{0, 0, 1}, {0, 1}};
    // j_0: h0,h1 -> a0, h2 -> a1; j_1: k0 -> b0, k1 -> b1 (natural & constant on fibers of q).
    const sets::Family j = {{0, 0, 1}, {0, 1}};

    const auto ctx = verify_contextual_factorization(C, H, R, A, q, j);
    s.require("contextual factorization succeeds and returns a natural transformation π : R ⇒ A",
              ctx.verdict.holds() && ctx.factor.has_value() &&
              ctx.factor->at(0) == sets::Function({0, 1}) && ctx.factor->at(1) == sets::Function({0, 1}));

    // Break fiber constancy at c0: j_bad sends h0->a0, h1->a1 while q merges h0,h1 -> r0.
    // Keep j_bad natural by taking A_const = constant 1 at c1.
    const sets::Copresheaf A_const{"A1", {{"a0", "a1"}, {"*"}}, {{0, 1}, {0}, {0, 0}}};
    const sets::Family j_bad = {{0, 1, 1}, {0, 0}};
    const auto ctx_fail = verify_contextual_factorization(C, H, R, A_const, q, j_bad);
    s.require("contextual factorization refuses fiber violation and names the failing context",
              ctx_fail.verdict.fails() && ctx_fail.verdict.piece("context") == "0");
  }

  // ---- 5. Randomised agreement with brute force --------------------------------------------------------------------------
  {
    calx::random::Stream rng(20261129, 1, 0, 0);
    std::size_t mismatch = 0;
    for (int trial = 0; trial < 200; trial++) {
      const std::size_t nH = 3 + rng.below(4);
      const std::size_t nS = 2 + rng.below(3);
      const std::size_t nR = 2 + rng.below(3);
      FiniteSet H{"H", {}}, S{"S", {}}, R{"R", {}};
      for (std::size_t i = 0; i < nH; i++) H.elements.push_back("h" + std::to_string(i));
      for (std::size_t i = 0; i < nS; i++) S.elements.push_back("s" + std::to_string(i));
      for (std::size_t i = 0; i < nR; i++) R.elements.push_back("r" + std::to_string(i));
      FiniteMap e{"e", H, S, std::vector<Index>(nH)}, q{"q", H, R, std::vector<Index>(nH)};
      for (std::size_t i = 0; i < nH; i++) {
        e.image[i] = static_cast<Index>(rng.below(nS));
        q.image[i] = static_cast<Index>(rng.below(nR));
      }
      // Brute-force kernel condition + surjectivity.
      bool brute_surj = true;
      for (Index s_idx = 0; s_idx < nS; s_idx++) {
        bool hit = false;
        for (Index h = 0; h < nH; h++) if (e.image[h] == s_idx) hit = true;
        if (!hit) brute_surj = false;
      }
      bool brute_kp = true;
      for (Index h1 = 0; h1 < nH; h1++)
        for (Index h2 = 0; h2 < nH; h2++)
          if (e.image[h1] == e.image[h2] && q.image[h1] != q.image[h2]) brute_kp = false;

      const auto res = verify_factorization(e, q);
      if (res.verdict.holds() != (brute_surj && brute_kp)) mismatch++;
    }
    s.require("200 random finite maps agree 100% with brute-force surjectivity + kernel-pair criterion", mismatch == 0);
  }

  // ---- 6. Coarsest stable refinement quotient & shortest separating path --------------------------------------------------
  {
    // Three-state counterexample H={a,b,c}, q(a)=q(b)=0, q(c)=1, T(a)=a, T(b)=c, T(c)=c.
    // Initial ker(q) has 2 classes; 1 refinement round splits {a, b} via T into 3 stable classes!
    const FiniteSet H{"H", {"a", "b", "c"}};
    const FiniteSet R{"R", {"0", "1"}};
    const FiniteMap q{"q", H, R, {0, 0, 1}};
    const FiniteMap T{"T", H, H, {0, 2, 2}};
    const auto ref = coarsest_stable_refinement(H, {T}, q);
    s.require("coarsest stable refinement splits 3-state counterexample into 3 stable classes in 1 round",
              ref.verdict.holds() && ref.quotient_set.size() == 3 && ref.rounds == 1 && ref.initial_classes == 2);
    const auto sep = ref.separating_path(0, 1, {T});
    s.require("shortest separating path between a and b has length 1 (generator T)",
              sep.has_value() && sep->size() == 1 && (*sep)[0] == 0);

    // Sharpness of N - k bound: countdown chain {0, 1, 2, 3} with T(n)=max(n-1, 0), readout(0)=1 else 0.
    // N = 4, k = 2 => N - k = 2 strict rounds; pair (2, 3) separates at exact depth 2!
    const FiniteSet C4{"Countdown4", {"0", "1", "2", "3"}};
    const FiniteSet B2{"Bit", {"zero", "one"}};
    const FiniteMap b_zero{"is_zero", C4, B2, {1, 0, 0, 0}};
    const FiniteMap dec{"dec", C4, C4, {0, 0, 1, 2}};
    const auto ref4 = coarsest_stable_refinement(C4, {dec}, b_zero);
    const auto sep23 = ref4.separating_path(2, 3, {dec});
    s.require("countdown chain hits exact sharp bound N - k = 2 rounds and separates (2, 3) in 2 steps",
              ref4.verdict.holds() && ref4.quotient_set.size() == 4 && ref4.rounds == 2 &&
              sep23.has_value() && sep23->size() == 2);
  }

  // ---- 7. Joint realisable archive (excluding spurious cross-pairs) -------------------------------------------------------
  {
    const FiniteSet S{"Records", {"x0", "x1"}};
    const FiniteSet A{"Reading1", {"no", "yes"}};
    const FiniteSet B{"Reading2", {"no", "yes"}};
    const FiniteMap r1{"r1", S, A, {0, 1}};
    const FiniteMap r2{"r2", S, B, {0, 1}};
    const auto ja = build_joint_archive(r1, r2);
    s.require("joint archive keeps only 2 realisable diagonal pairs out of 4 Cartesian pairs",
              ja.verdict.holds() && ja.archive_set.size() == 2 && ja.witnesses.size() == 2);
  }

  // ---- 8. Universal-algebra operation descent (k-ary congruence) ----------------------------------------------------------
  {
    // Subsets of {a, b}: 0=∅, 1={a}, 2={b}, 3={a,b}; cardinality readout r: {0->0, 1->1, 2->1, 3->2}.
    // Binary set union fails congruence on ({a},{a}) vs ({a},{b}) because both have counts (1,1) yet |{a}∪{a}|=1 ≠ 2=|{a}∪{b}|!
    const FiniteSet Sub{"Subsets", {"∅", "{a}", "{b}", "{a,b}"}};
    const FiniteSet Card{"Card", {"0", "1", "2"}};
    const FiniteMap card{"card", Sub, Card, {0, 1, 1, 2}};
    std::vector<Index> union_tbl(16);
    for (Index i = 0; i < 4; i++)
      for (Index j = 0; j < 4; j++) union_tbl[i * 4 + j] = (i | j);
    const auto u_fail = verify_operation_descent(card, 2, union_tbl, "union");
    s.require("set union fails cardinality congruence and returns witnessing tuple pair",
              u_fail.verdict.fails() && u_fail.counterexample_tuples.has_value());

    // Addition mod 4 descends cleanly along parity (mod 2).
    const FiniteSet Z4{"Z4", {"0", "1", "2", "3"}};
    const FiniteSet Z2{"Z2", {"even", "odd"}};
    const FiniteMap parity{"mod2", Z4, Z2, {0, 1, 0, 1}};
    std::vector<Index> add4(16);
    for (Index i = 0; i < 4; i++)
      for (Index j = 0; j < 4; j++) add4[i * 4 + j] = (i + j) % 4;
    const auto p_ok = verify_operation_descent(parity, 2, add4, "add4");
    s.require("addition mod 4 descends uniquely along parity to addition mod 2",
              p_ok.verdict.holds() && p_ok.descended_table.has_value() && (*p_ok.descended_table)[3] == 0);
  }

  // ---- 9. Filtered relational survival & detailed run witness -------------------------------------------------------------
  {
    const FiniteSet X{"X", {"x0", "x1", "x2"}};
    FiniteRelation step{"step", X, X, {{1, 1, 0}, {0, 0, 1}, {0, 0, 1}}};
    const auto ok_surv = verify_filtered_survival({step, step}, {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}});
    s.require("filtered relational survival builds verified concrete run x0 -> x1 -> x2",
              ok_surv.verdict.holds() && ok_surv.witness_run == std::vector<Index>{0, 1, 2});

    const auto bad_surv = verify_filtered_survival({step, step}, {{1, 0, 0}, {0, 0, 1}, {0, 0, 1}});
    s.require("impossible intermediate filter detected at exact stage 1",
              bad_surv.verdict.fails() && bad_surv.extinct_stage.has_value() && *bad_surv.extinct_stage == 1);
  }

  return s.done();
}
