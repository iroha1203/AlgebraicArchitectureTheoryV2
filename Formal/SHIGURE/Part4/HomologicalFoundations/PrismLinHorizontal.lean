import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinBasic
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleFunctor
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-! # Free modules on the actual horizontal variables in C.1 -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open CategoryTheory AlgebraicTopology PolynomialResolution
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Linearize the variables of the (j+1)-st free polynomial algebra in
the double resolution, keeping the actual horizontal simplicial operators. -/
def labelModule (j : ℕ) : SimplicialObject (ModuleCat.{u} A) where
  obj i := ModuleCat.of A (labels f j i.unop.len →₀ A)
  map g := ModuleCat.ofHom (push A (horizontal f g.unop.toOrderHom j))
  map_id i := by
    change ModuleCat.ofHom (push A (horizontal f (OrderHom.id :
      Fin (i.unop.len+1) →o _) j)) = _
    rw [horizontal_id]
    exact congrArg ModuleCat.ofHom (Finsupp.lmapDomain_id A A)
  map_comp g h := by
    change ModuleCat.ofHom (push A
      (horizontal f (g.unop.toOrderHom.comp h.unop.toOrderHom) j)) = _
    rw [← horizontal_comp]
    exact congrArg ModuleCat.ofHom (Finsupp.lmapDomain_comp A A
      (horizontal f g.unop.toOrderHom j) (horizontal f h.unop.toOrderHom j))

/-- This is precisely the differential of the alternating face complex,
including its signs and the order of the simplex coordinates. -/
theorem boundary_eq (j n : ℕ) :
    boundary A (labelFace f j) n =
      (((alternatingFaceMapComplex _).obj (labelModule f j)).d (n+1) n).hom := by
  rw [boundary, ← Fin.sum_univ_eq_sum_range, alternatingFaceMapComplex_obj_d,
    AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [labelFace, min_eq_left (Nat.le_of_lt_succ i.isLt)]
  rfl

/-- The square of the linearized horizontal differential vanishes. -/
theorem boundary_sq (j n : ℕ) (x : labels f j (n+2) →₀ A) :
    boundary A (labelFace f j) n (boundary A (labelFace f j) (n+1) x) = 0 := by
  rw [boundary_eq, boundary_eq]
  exact ConcreteCategory.congr_hom
    (((alternatingFaceMapComplex _).obj (labelModule f j)).d_comp_d _ _ _) x

end SHIGURE.Transitivity.Prism
