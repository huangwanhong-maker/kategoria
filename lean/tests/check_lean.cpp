// Checks of kategoria::lean: pure Lean 4 emission for factorization obligations (holding and counterexample refutation)
// and update-commutation squares.

#include <kategoria/lean/export.hpp>

#include <calx/verification/check.hpp>

#include <string>

using namespace kategoria;
using namespace kategoria::factorization;
using namespace kategoria::lean;

int main() {
  calx::verification::Suite s;

  // Holding factorization emits dMap + factorization_holds + #print axioms.
  {
    const FiniteSet H{"H", {"h0", "h1", "h2"}};
    const FiniteSet S{"S", {"s0", "s1"}};
    const FiniteSet R{"R", {"r0", "r1"}};
    const FiniteMap e{"e", H, S, {0, 0, 1}};
    const FiniteMap q{"q", H, R, {0, 0, 1}};
    const std::string src = export_factorization_obligation("Noetarium.ExportTest.Ok", e, q);
    s.require("holding factorization emits dMap and factorization_holds theorem",
              src.find("def dMap") != std::string::npos &&
              src.find("theorem factorization_holds") != std::string::npos &&
              src.find("#print axioms Noetarium.ExportTest.Ok.factorization_holds") != std::string::npos);
  }

  // Failing update square (H={a,b,c}, R={0,1}) emits refutation proof using counterexample (0, 1).
  {
    const FiniteSet H{"H", {"a", "b", "c"}};
    const FiniteSet R{"R", {"0", "1"}};
    const FiniteMap q{"q", H, R, {0, 0, 1}};
    const FiniteMap T{"T", H, H, {0, 2, 2}};
    const std::string src = export_update_square_obligation("Noetarium.ExportTest.Counter", q, T);
    s.require("failing update square emits refutation theorem and #print axioms",
              src.find("theorem update_square_no_deterministic_factor") != std::string::npos &&
              src.find("#print axioms Noetarium.ExportTest.Counter.update_square_no_deterministic_factor") != std::string::npos);
  }

  return s.done();
}
