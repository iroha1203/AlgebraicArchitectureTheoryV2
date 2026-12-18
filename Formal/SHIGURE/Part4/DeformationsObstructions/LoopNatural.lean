import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDomain

/-! # Conjugation on every subintersection in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Opposite Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
variable (D : Diagram.{u,v,t,r,z} U) {A B : Region U}
variable {a b c : Tag D.G A}

/-- Naturality of conjugation under the given restriction of comparisons. -/
theorem restrict_transport (h : B ≤ A) (f : D.obj b ⟶ D.obj a) (x : Aut (D.obj b)) :
    restrict D h (transport f x) = transport (D.cut h f) (restrict D h x) := by
  apply Aut.ext
  rw [restrict_hom,transport_hom,transport_hom,restrict_hom,D.cut_comp,D.cut_comp,D.cut_inv]

/-- The loop on a smaller domain is the restriction of the original loop. -/
theorem restrict_defect (h : B ≤ A) (f : D.obj b ⟶ D.obj a) (g : D.obj c ⟶ D.obj b) (i : D.obj c ⟶ D.obj a) :
    restrict D h (defect f g i) = defect (D.cut h f) (D.cut h g) (D.cut h i) := by
  apply Aut.ext
  rw [restrict_hom,defect_hom,defect_hom,D.cut_comp,D.cut_comp,D.cut_inv]

/-- The transition acts by an isomorphism of group presheaves on
the whole overlap, even on sections which do not extend. -/
def conjugate (f : D.obj b ⟶ D.obj a) :
    (system D b).groups ≅ (system D a).groups :=
  NatIso.ofComponents (fun X =>
    MulEquiv.toGrpIso (transport (D.cut X.unop.property f))) (by
    intro X Y i
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    have h : Y.unop.val ≤ X.unop.val := i.unop.le
    have e := restrict_transport D h (D.cut X.unop.property f) x
    rw [D.cut_cut] at e
    exact e.symm)

end SHIGURE.Banded.Loop
