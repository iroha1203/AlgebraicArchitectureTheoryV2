import Formal.SHIGURE.Part5.Diagnostics.LocalDual
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定理16.6　双対複体の一次コホモロジーと評価

## Implementation notes

任意の三項の両向きの零延長を扱い、双対三項の商を通じて代表元の評価式を得る。
-/

open CategoryTheory Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module ℚ X] [Module ℚ Y] [Module ℚ Z]
  (f : X →ₗ[ℚ] Y) (g : Y →ₗ[ℚ] Z) (h : g.comp f = 0)

/-- 定理16.6 の三項の双対複体。 -/
abbrev dualUp := Three.complex (ShortComplex.mk (ModuleCat.ofHom g.dualMap)
  (ModuleCat.ofHom f.dualMap) (ModuleCat.hom_ext (dual_relation f g h)))

/-- 定理16.6 の双対複体の一次コホモロジーから元の三項の商の双対への同型。 -/
def upEval : (dualUp f g h).homology 1 ≃ₗ[ℚ] Dual ℚ (Middle f g h) :=
  (cohomologyIso (dualUp f g h) 1).toLinearEquiv.trans (equivDual f g h)

/-- 定理16.6 の双対複体の同型は同じサイクルでの評価を保つ。 -/
theorem upEval_class (z : LinearMap.ker f.dualMap) (v : LinearMap.ker g) :
    upEval f g h (classOf (dualUp f g h) 1 z) (cls f g h v) = z.val v.val := by
  rw [upEval, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, cohomologyIso_classOf]
  rfl

end SHIGURE.Diagnostic.Image
