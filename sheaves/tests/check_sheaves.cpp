// Checks of kategoria::sheaves: finite sites, presheaves, genuine sheaf verification, overlap mismatches, compatible
// non-gluable obstructions, locality failures, and exact abelian Čech H¹ trivialisations and holonomy obstructions over
// both ℤ and ℤ/2.

#include <kategoria/sheaves/sheaf.hpp>

#include <calx/verification/check.hpp>

#include <string>
#include <vector>

using namespace kategoria;
using namespace kategoria::sheaves;

namespace {

// Poset of open sets: U_AB (0), U_A (1), U_B (2), U (3) with inclusions U_AB → U_A → U and U_AB → U_B → U.
// Arrows:
//   0..3 identities; 4: U_AB -> U_A; 5: U_AB -> U_B; 6: U_A -> U; 7: U_B -> U; 8: U_AB -> U.
finite::Category two_patch_poset() {
  const std::vector<std::vector<char>> leq = {
      {1, 1, 1, 1},  // U_AB <= all
      {0, 1, 0, 1},  // U_A <= U_A, U
      {0, 0, 1, 1},  // U_B <= U_B, U
      {0, 0, 0, 1},  // U <= U
  };
  auto C = finite::preorder({"U_AB", "U_A", "U_B", "U"}, leq, "TwoPatch");
  return C;
}

}  // namespace

int main() {
  calx::verification::Suite s;

  // ---- 1. Genuine sheaf on a two-patch open cover ------------------------------------------------------------------------
  {
    const auto C = two_patch_poset();
    const Index uA = C.hom(1, 3)[0];   // U_A → U
    const Index uB = C.hom(2, 3)[0];   // U_B → U
    const Index pA = C.hom(0, 1)[0];   // U_AB → U_A
    const Index pB = C.hom(0, 2)[0];   // U_AB → U_B
    const Index uAB = C.hom(0, 3)[0];  // U_AB → U

    Site site{"TwoPatchSite", C, {{"cover_U", 3, {uA, uB}}}};
    s.require("two-patch site validates cleanly", validate_site(site).holds());

    // Functions into {0, 1} on a 2-point space {a, b} with U_A={a}, U_B={b}, U_AB=∅ (empty overlap has 1 section "*").
    // Sections: P(U_AB)={*}, P(U_A)={0,1}, P(U_B)={0,1}, P(U)={00, 01, 10, 11}.
    Presheaf P;
    P.name = "BoolFuncs";
    P.sections = {{"*"}, {"0", "1"}, {"0", "1"}, {"00", "01", "10", "11"}};
    P.restrict.resize(C.size());
    for (Index a = 0; a < C.objects.size(); a++) P.restrict[C.identity[a]] = finite::detail::iota(P.size(a));
    P.restrict[pA] = {0, 0};          // P(U_A) -> P(U_AB)
    P.restrict[pB] = {0, 0};          // P(U_B) -> P(U_AB)
    P.restrict[uA] = {0, 0, 1, 1};    // first bit
    P.restrict[uB] = {0, 1, 0, 1};    // second bit
    P.restrict[uAB] = {0, 0, 0, 0};   // U -> U_AB

    s.require("BoolFuncs is a valid contravariant presheaf", verify_presheaf(C, P).holds());
    s.require("BoolFuncs satisfies the full sheaf condition (locality + unique gluing)", verify_sheaf(site, P).holds());

    const auto gr = check_local_gluing(site, P, {0, {1, 0}});
    s.require("local sections (1, 0) glue uniquely to global section 10",
              gr.verdict.holds() && gr.kind == "glued" && gr.verdict.piece("global") == "10");
  }

  // ---- 2. Gluing obstruction and overlap mismatch on a shared overlap ----------------------------------------------------
  {
    const auto C = two_patch_poset();
    const Index uA = C.hom(1, 3)[0];
    const Index uB = C.hom(2, 3)[0];
    const Index pA = C.hom(0, 1)[0];
    const Index pB = C.hom(0, 2)[0];
    const Index uAB = C.hom(0, 3)[0];
    Site site{"OverlapSite", C, {{"cover_U", 3, {uA, uB}}}};

    // Presheaf where U_AB has 2 values {broad, narrow}, U_A and U_B each have {broad, narrow} restricting by identity,
    // while global P(U) only holds {broad} (cannot glue narrow + narrow globally!).
    Presheaf P;
    P.name = "RestrictedGlobal";
    P.sections = {{"broad", "narrow"}, {"broad", "narrow"}, {"broad", "narrow"}, {"broad"}};
    P.restrict.resize(C.size());
    for (Index a = 0; a < C.objects.size(); a++) P.restrict[C.identity[a]] = finite::detail::iota(P.size(a));
    P.restrict[pA] = {0, 1};
    P.restrict[pB] = {0, 1};
    P.restrict[uA] = {0};
    P.restrict[uB] = {0};
    P.restrict[uAB] = {0};

    s.require("RestrictedGlobal is a valid presheaf", verify_presheaf(C, P).holds());

    // Incompatible local family (broad on U_A, narrow on U_B) -> overlap_mismatch on U_AB.
    const auto mis = check_local_gluing(site, P, {0, {0, 1}});
    s.require("disagreeing local readings flagged as overlap_mismatch at U_AB",
              mis.verdict.fails() && mis.kind == "overlap_mismatch" && mis.verdict.piece("overlap") == "U_AB");

    // Compatible local family (narrow on U_A, narrow on U_B) -> gluing_obstruction!
    const auto obs = check_local_gluing(site, P, {0, {1, 1}});
    s.require("compatible non-gluable local readings flagged as gluing_obstruction",
              obs.verdict.fails() && obs.kind == "gluing_obstruction");

    s.require("verify_sheaf rejects RestrictedGlobal due to gluing obstruction", verify_sheaf(site, P).fails());
  }

  // ---- 3. Locality (separation) failure ----------------------------------------------------------------------------------
  {
    const auto C = two_patch_poset();
    const Index uA = C.hom(1, 3)[0];
    const Index uB = C.hom(2, 3)[0];
    const Index pA = C.hom(0, 1)[0];
    const Index pB = C.hom(0, 2)[0];
    const Index uAB = C.hom(0, 3)[0];
    Site site{"LocalitySite", C, {{"cover_U", 3, {uA, uB}}}};

    // Two distinct global readings g1, g2 collapse to the same local reading * on both patches.
    Presheaf P;
    P.name = "NonSeparated";
    P.sections = {{"*"}, {"*"}, {"*"}, {"g1", "g2"}};
    P.restrict.resize(C.size());
    for (Index a = 0; a < C.objects.size(); a++) P.restrict[C.identity[a]] = finite::detail::iota(P.size(a));
    P.restrict[pA] = {0};
    P.restrict[pB] = {0};
    P.restrict[uA] = {0, 0};
    P.restrict[uB] = {0, 0};
    P.restrict[uAB] = {0, 0};

    const auto amb = check_local_gluing(site, P, {0, {0, 0}});
    s.require("multiple global sections flagged as ambiguous_gluing",
              amb.verdict.fails() && amb.kind == "ambiguous_gluing" && amb.global_sections.size() == 2);
    s.require("verify_sheaf rejects NonSeparated due to locality failure", verify_sheaf(site, P).fails());
  }

  // ---- 4. Abelian Čech H¹: trivial cocycle, non-trivial ℤ and ℤ/2 obstructions, and non-cocycle -------------------------
  {
    // Triangle nerve of 3 overlapping language/jurisdiction patches U_0, U_1, U_2 with pairwise overlaps only (no triple
    // overlap, or triple overlap absent when checking S¹ cover; here all 3 edges present: (0,1), (1,2), (0,2)).
    const CechCover tri_empty_triple{"CircleCover", {"EN", "FR", "ZH"}, {{0, 1}, {1, 2}, {0, 2}}};

    // Case A: Exact coboundary from g = (0, 3, 5) => c_01 = 3, c_12 = 2, c_02 = 5 (note c_01 + c_12 - c_02 = 0).
    const auto r_triv = check_cech_h1(tri_empty_triple, {{3, 2, 5}, 0});
    s.require("exact coboundary vanishes in H¹(U, ℤ) with verified 0-cochain",
              r_triv.verdict.holds() && r_triv.is_cocycle && r_triv.is_coboundary && r_triv.h0_rank == 1 &&
              (r_triv.trivialization[1] - r_triv.trivialization[0] == 3) &&
              (r_triv.trivialization[2] - r_triv.trivialization[1] == 2) &&
              (r_triv.trivialization[2] - r_triv.trivialization[0] == 5));

    // Case B: Non-cocycle on triangle (all three overlaps present => triple (0,1,2) checked: c_01 + c_12 - c_02 = 1 ≠ 0).
    const auto r_noncocycle = check_cech_h1(tri_empty_triple, {{1, 1, 1}, 0});
    s.require("failing triple-overlap cocycle condition rejected with δ¹ defect",
              r_noncocycle.verdict.fails() && !r_noncocycle.is_cocycle && r_noncocycle.holonomy == 1);

    // Case C: 4-patch circle cover (no triple overlaps!) with genuine non-trivial H¹(S¹, ℤ) holonomy = 1!
    // Edges: (0,1), (1,2), (2,3), (0,3). Let c_01=1, c_12=0, c_23=0, c_03=0 => around cycle 0→1→2→3→0 sum = 1 ≠ 0.
    const CechCover ring{"FourPatchRing", {"U0", "U1", "U2", "U3"}, {{0, 1}, {1, 2}, {2, 3}, {0, 3}}};
    const auto r_obs_z = check_cech_h1(ring, {{1, 0, 0, 0}, 0});
    s.require("4-patch ring cocycle has non-trivial H¹(S¹, ℤ) obstruction with certified holonomy cycle",
              r_obs_z.verdict.fails() && r_obs_z.is_cocycle && !r_obs_z.is_coboundary &&
              (r_obs_z.holonomy == 1 || r_obs_z.holonomy == -1) && r_obs_z.obstruction_cycle.size() == 5);

    // Case D: Möbius strip obstruction in H¹(S¹, ℤ/2): c = (1, 0, 0, 0) mod 2 => holonomy 1 mod 2.
    const auto r_mobius = check_cech_h1(ring, {{1, 0, 0, 0}, 2});
    s.require("Möbius cocycle detected as non-trivial obstruction in H¹(S¹, ℤ/2)",
              r_mobius.verdict.fails() && r_mobius.is_cocycle && !r_mobius.is_coboundary && r_mobius.holonomy == 1);

    // Case E: Double twist (1, 1, 0, 0) mod 2 IS trivial in H¹(S¹, ℤ/2) (holonomy 2 ≡ 0 mod 2)!
    const auto r_double = check_cech_h1(ring, {{1, 1, 0, 0}, 2});
    s.require("double twist trivialises in H¹(S¹, ℤ/2) with verified mod-2 0-cochain",
              r_double.verdict.holds() && r_double.is_cocycle && r_double.is_coboundary);
  }

  return s.done();
}
