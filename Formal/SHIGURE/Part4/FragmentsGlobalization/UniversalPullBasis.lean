import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFreeProjective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Pulling the signed differential through the coefficient map

Proposition 13.7(4). Scalar extension takes each free generator to its counterpart.
The calculation uses only a ring map, before fixing the integral point.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic
open scoped TensorProduct
namespace Pull
variable {R T : Type u} [CommRing R] [CommRing T] (g : R →+* T)

/-- The basis obtained by extending the coefficients of each generator. -/
def base : Module.Basis ℕ T ((ModuleCat.extendScalars g).obj (ModuleCat.of R (F R))) :=
  letI := g.toAlgebra
  (freeBasis R).baseChange T

/-- Identify both free modules after changing coefficients. -/
def identify : (ModuleCat.extendScalars g).obj (ModuleCat.of R (F R)) ≅
    ModuleCat.of T (F T) :=
  ((base g).equiv (freeBasis T) (Equiv.refl ℕ)).toModuleIso

/-- The actual image of each extended generator. -/
theorem identify_apply (n : ℕ) : (identify g).hom (base g n) = e T n :=
  Module.Basis.equiv_apply _ _ _ _

/-- The extended differential still has the original integer coefficients. -/
theorem signed (n : ℕ) :
    (ModuleCat.extendScalars g).map (ModuleCat.ofHom (-b R)) (base g n) =
      -(base g n - (base g (n+1) + base g (n+1))) := by
  letI := g.toAlgebra
  have h (m : ℕ) : base g m = (1 : T) ⊗ₜ[R] e R m :=
    (freeBasis R).baseChange_apply T m
  rw [h,h,ModuleCat.ExtendScalars.map_tmul]
  change (1 : T) ⊗ₜ[R] (-(b R (e R n))) = _
  rw [relation,two_smul,TensorProduct.tmul_neg,TensorProduct.tmul_sub,TensorProduct.tmul_add]

end Pull

end SHIGURE.Universal
