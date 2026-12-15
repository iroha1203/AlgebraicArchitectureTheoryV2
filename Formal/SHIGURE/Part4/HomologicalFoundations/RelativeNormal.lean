import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeVert
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeAxis
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-! # Normalizing the augmented column of relative forms (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open AlgebraicTopology

/-- A equipped with the specified B-algebra structure. -/
def overBase : CommAlgCat.{u} B :=
  letI := f.toAlgebra
  CommAlgCat.of B A

/-- The empty ordinal acts as the identity at the augmented stage,
so the B-algebra action here is induced by the given map. -/
theorem firstAug_zero : (firstAug f 0 : B →ₐ[k] A) = f := by
  have h : empty 0 = OrderHom.id := OrderHom.ext _ _ (funext fun i => Fin.elim0 i)
  unfold firstAug
  rw [h, pull_id]
  rfl

/-- Change the algebra structure in the polynomial resolution along
an equality of the defining ring maps. -/
private def overBaseIso (g : B →ₐ[k] A) (e : g = f) :
    (Cotangent.forms (overBase g) : SimplicialObject (ModuleCat.{u} A)) ≅
      Cotangent.forms (overBase f) := by
  subst g
  exact Iso.refl _

/-- Comparison before normalization, in every simplicial degree. -/
def relativeFormsIso :
    axisTower f ⋙ Tower.relative A ≅ Cotangent.forms (overBase f) :=
  (NatIso.ofComponents (fun j => relativeColumn f j.unop.len)
    (fun v => relativeColumn_natural f v.unop.toOrderHom) :
      axisTower f ⋙ Tower.relative A ≅ Cotangent.forms (target f 0)) ≪≫
    overBaseIso f (firstAug f 0) (firstAug_zero f)

end SHIGURE.Transitivity
