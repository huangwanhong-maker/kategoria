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

  return s.done();
}
