import Formal.SHIGURE.Part5.Spectral.TestRecover
import Formal.SHIGURE.Part5.Spectral.SpectrumTest

/-!
# 定理D.8・16.32　双対数の実現を商の試験対象として読む

## Implementation notes

例6.8 の実現をフレーム torsor に移し、第6章の逆関手から読み直す。
空支持と一元支持に対応する根の有無を同じ幾何点で照合する。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open scoped Pseudofunctor.StrongTrans

open SHIGURE.FiniteRoot SHIGURE.RealizationFamilies.Quotient.Examples Spectral

/-- 定理D.8 の全試験への適用。例6.8 の双対数上の実現を商に移した後でも、
同じ幾何点で一元支持の根は存在し、空支持の根は存在しない。 -/
theorem frames_test (k : Type u) [CommRing k] (a : k) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of (DualNumber k))) :
    let E := squareZeroDualRealization k a
    let Y := framed (squareZeroLaws k) (fun _ => 1) E
    let p := product (squareZeroLaws k) (fun _ => 1) (L := PUnit) (S := PUnit)
      (r := fun _ _ => PUnit.unit) (fun _ _ => single k) Y PUnit.unit
    (values (p Set.univ) (Scalar.toChartMap x)).Nonempty ∧
      ¬ (values (p ∅) (Scalar.toChartMap x)).Nonempty := by
  dsimp only
  rw [product_framed]
  exact dual_values_test k a x

end SHIGURE.Diagnostic.Tests
