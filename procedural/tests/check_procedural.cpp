// Checks of kategoria::procedural: typed event quivers, path composition, deterministic and relational transition
// functors, verified noncommutativity on the deduct-and-cap example (C(D(100))=80 ≠ 70=D(C(100))), and strict 2-category
// interchange law verification (passing and planted violation).

#include <kategoria/procedural/paths.hpp>

#include <calx/verification/check.hpp>

#include <algorithm>
#include <string>
#include <vector>

using namespace kategoria;
using namespace kategoria::procedural;

int main() {
  calx::verification::Suite s;

  // ---- 1. Noncommutativity of procedural order: deduct 20 (floor 0) vs cap at 90 -----------------------------------------
  {
    // Carrier: multiples of 10 from 0 to 100 (11 elements: 0, 10, ..., 100).
    FiniteSet Amounts{"Amounts", {}};
    for (int v = 0; v <= 100; v += 10) Amounts.elements.push_back(std::to_string(v));

    std::vector<Index> deduct_img(11), cap_img(11);
    for (Index i = 0; i < 11; i++) {
      const int v = static_cast<int>(i) * 10;
      deduct_img[i] = static_cast<Index>(std::max(0, v - 20) / 10);
      cap_img[i] = static_cast<Index>(std::min(v, 90) / 10);
    }

    const EventQuiver Q{"BenefitProcedure", {"ClaimState"}, {{"deduct_20", 0, 0}, {"cap_90", 0, 0}}};
    const DeterministicSemantics I{
        "OrderSemantics",
        {Amounts},
        {{"D", Amounts, Amounts, deduct_img}, {"C", Amounts, Amounts, cap_img}},
    };

    s.require("procedural semantics validates cleanly", validate_semantics(Q, I).holds());

    const Path p_DC{"C∘D", 0, 0, {0, 1}};  // deduct first, then cap: C(D(100)) = C(80) = 80
    const Path p_CD{"D∘C", 0, 0, {1, 0}};  // cap first, then deduct: D(C(100)) = D(90) = 70

    const auto cmp = check_paths_commute(Q, I, p_DC, p_CD);
    s.require("C∘D and D∘C do not commute and witness input 100 yields 80 ≠ 70",
              cmp.verdict.fails() && cmp.witness_input.has_value() && *cmp.witness_input == 10 &&
              *cmp.left_output == 8 && *cmp.right_output == 7 &&
              cmp.verdict.piece("at") == "100" && cmp.verdict.piece("left") == "80" && cmp.verdict.piece("right") == "70");

    // Commuting pair: cap followed by cap equals cap.
    const Path p_C{"C", 0, 0, {1}};
    const Path p_CC{"C∘C", 0, 0, {1, 1}};
    s.require("idempotent cap commutes with double cap on all 11 states", check_paths_commute(Q, I, p_C, p_CC).verdict.holds());

    // Relational semantics check on the same pair.
    const RelationalSemantics I_rel{
        "RelOrderSemantics",
        {Amounts},
        {factorization::graph_of(I.transitions[0]), factorization::graph_of(I.transitions[1])},
    };
    s.require("relational semantics also detects C∘D ≠ D∘C", check_paths_commute_rel(Q, I_rel, p_DC, p_CD).fails());
    s.require("relational semantics confirms C = C∘C", check_paths_commute_rel(Q, I_rel, p_C, p_CC).holds());
  }

  // ---- 2. Strict 2-category (thin hom-poset 2-category) & planted interchange failure --------------------------------------
  {
    // Base 1-category: ordinal(3) (objects 0, 1, 2; arrows 0:id0, 1:id1, 2:id2, 3:0→1, 4:0→2, 5:1→2).
    // Give each 1-morphism its identity 2-cell (a locally discrete strict 2-category).
    const auto C = finite::chain(3);
    const std::size_t n = C.size();
    StrictTwoCategory T;
    T.name = "LocallyDiscreteOrd3";
    T.base = C;
    for (Index f = 0; f < n; f++) {
      T.cells.push_back({"id2_" + C.arrows[f].name, f, f});
      T.id2.push_back(f);
    }
    T.vtable.assign(n * n, none);
    T.htable.assign(n * n, none);
    for (Index f = 0; f < n; f++) T.vtable[f * n + f] = f;
    for (Index g = 0; g < n; g++)
      for (Index f = 0; f < n; f++)
        if (C.cod(f) == C.dom(g)) T.htable[g * n + f] = C.compose(g, f);

    s.require("locally discrete 2-category over ordinal(3) passes all strict 2-category laws",
              verify_strict_two_category(T).holds());

    // Now build a non-trivial 2-category with two parallel 1-morphisms f, g : A → B and a non-identity 2-cell α : f ⇒ g
    // plus a post-composition 1-morphism h : B → C and whiskered 2-cell h*α : hf ⇒ hg.
    // Objects: A(0), B(1), C(2).
    // Arrows: 0:idA, 1:idB, 2:idC, 3:f(A→B), 4:g(A→B), 5:h(B→C), 6:hf(A→C), 7:hg(A→C).
    const auto B1 = finite::assemble(
        "Whisker1", {"A", "B", "C"},
        {{"idA", 0, 0}, {"idB", 1, 1}, {"idC", 2, 2}, {"f", 0, 1}, {"g", 0, 1}, {"h", 1, 2}, {"hf", 0, 2}, {"hg", 0, 2}},
        {0, 1, 2},
        [](Index y, Index x) -> Index {
          if (y <= 2) return x;
          if (x <= 2) return y;
          if (y == 5 && x == 3) return 6;
          if (y == 5 && x == 4) return 7;
          return none;
        });

    StrictTwoCategory W;
    W.name = "Whisker2";
    W.base = B1;
    // 2-cells: 0..7 are id2 of arrows 0..7; 8 is α: f(3) ⇒ g(4); 9 is h*α: hf(6) ⇒ hg(7).
    for (Index f = 0; f < 8; f++) {
      W.cells.push_back({"id_" + B1.arrows[f].name, f, f});
      W.id2.push_back(f);
    }
    W.cells.push_back({"α", 3, 4});
    W.cells.push_back({"h*α", 6, 7});
    const std::size_t k = W.cells.size();
    W.vtable.assign(k * k, none);
    W.htable.assign(k * k, none);
    for (Index a = 0; a < k; a++) {
      W.vtable[a * k + W.id2[W.cells[a].src_1]] = a;
      W.vtable[W.id2[W.cells[a].tgt_1] * k + a] = a;
    }
    for (Index y = 0; y < 8; y++)
      for (Index x = 0; x < 8; x++)
        if (B1.cod(x) == B1.dom(y)) W.htable[y * k + x] = B1.compose(y, x);
    // Whiskering identities and h * α = h*α.
    W.htable[1 * k + 8] = 8;  // idB * α = α
    W.htable[8 * k + 0] = 8;  // α * idA = α
    W.htable[5 * k + 8] = 9;  // h * α = h*α
    W.htable[2 * k + 9] = 9;  // idC * (h*α) = h*α
    W.htable[9 * k + 0] = 9;  // (h*α) * idA = h*α

    s.require("non-trivial whiskered 2-category satisfies all axioms including interchange",
              verify_strict_two_category(W).holds());

    // Plant an interchange violation by breaking h * α to map to id_hf (6) instead of h*α (9).
    StrictTwoCategory W_bad = W;
    W_bad.htable[5 * k + 8] = 6;
    s.require("planted interchange violation detected and refused",
              verify_strict_two_category(W_bad).fails());
  }

  return s.done();
}
