import Formal.SHIGURE.Part5.Diagnostics.MayerDelta
import Formal.SHIGURE.Part5.Diagnostics.CellHomology
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# 例20.15　持ち上げの微分による連結射の公式

## Implementation notes

定理16.24 の連結射を定義する短完全列の射に戻す。定義16.1 の閉元の類と
mathlib の類を閉元の包含で照合し、持ち上げとその微分の条件だけを残す。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic Diagnostic.Gluing
universe u r
noncomputable section
variable {Λ : Type r} [CommRing Λ]

/-- 定義16.1 の零次・一次の代表を短完全列の閉元表示に移すための公式。 -/
theorem representative (D : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)
    (z : LinearMap.ker (D.d n (n+1)).hom) :
    classOf D n z = D.homologyπ n
      (D.cyclesMk (i := n) z.val (n+1) ((ComplexShape.up ℤ).next_eq' rfl) z.property) := by
  apply congrArg (D.homologyπ n)
  apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
  exact (ConcreteCategory.congr_hom (cocyclesIso_inv_iCycles D n) z).trans
    (D.i_cyclesMk (i := n) z.val (n+1) ((ComplexShape.up ℤ).next_eq' rfl) z.property).symm

/-- 例20.15 の連結射の計算に使う式 (16.24b) の公式。 -/
theorem connecting_class {S : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℤ)}
    (h : S.ShortExact) (z : LinearMap.ker (S.X₃.d 0 (0+1)).hom)
    (x : S.X₂.X 0) (y : LinearMap.ker (S.X₁.d 1 (1+1)).hom)
    (hx : S.g.f 0 x = z.val) (hy : S.f.f 1 y.val = S.X₂.d 0 1 x) :
    connecting h 0 (classOf S.X₃ 0 z) = classOf S.X₁ 1 y := by
  rw [representative, representative]
  exact h.δ_apply 0 1 rfl z.val z.property x hx y.val hy 2 ((ComplexShape.up ℤ).next_eq' rfl)

end
end SHIGURE.LawSupport
