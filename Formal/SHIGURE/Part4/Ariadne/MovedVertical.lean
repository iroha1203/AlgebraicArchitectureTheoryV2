import Formal.SHIGURE.Part4.Ariadne.MovedCompletion

/-! # Reading both vertex comparisons in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace Moved
variable {A B : Moved H L S}

/-- The comparison of the new diagrams is vertical as a consequence of the square. -/
theorem gamma_vertical (f : A ⟶ B) (x : V) :
    p.map (f.gamma.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x)) := by
  rw [f.gamma_eq]
  exact map_arrow ((B.theta x * f.beta.app x) * (A.theta x)⁻¹)

/-- Return a Chapter 8 comparison to the two original diagrams. -/
def returned (h : L.P.Fixed H) (f : A.completion h ⟶ B.completion h) :
    A.original.rigid.diagram ≅ B.original.rigid.diagram :=
  A.changeIso ≪≫ f.fst.iso ≪≫ B.changeIso.symm

/-- Its formula on each vertex in travel order. -/
theorem returned_app (h : L.P.Fixed H) (f : A.completion h ⟶ B.completion h) (x : V) :
    (returned h f).hom.app (Shape.vertex K x) =
      arrow (A.theta x) ≫ f.fst.iso.hom.app (Shape.vertex K x) ≫ (B.theta x).val.inv := rfl

/-- Over a fixed vertex the comparison of completions preserves the recorded
identifications. There is no extra condition on the changed vertex. -/
theorem returned_fixed (h : L.P.Fixed H) (f : A.completion h ⟶ B.completion h)
    (x : V) (hx : x ∈ L.P.vertices) :
    (returned h f).hom.app (Shape.vertex K x) = 𝟙 (X x) := by
  let y : L.P.Point := ⟨x, hx⟩
  have k : f.fst.iso.hom.app (Shape.vertex K x) ≫
      (B.identification h).hom.app (Shape.vertex L.P.skeleton y) =
      (A.identification h).hom.app (Shape.vertex L.P.skeleton y) :=
    NatTrans.congr_app (congrArg Iso.hom
      (ConstrainedChanges.diagramCompletion_comparison _ _ f))
        (Shape.vertex L.P.skeleton y)
  rw [A.identification_app, B.identification_app] at k
  rw [returned_app]
  exact (congrArg (arrow (A.theta x) ≫ ·) k).trans (A.theta x).val.hom_inv_id

/-- Verticality of the displayed comparison implies verticality after transport back. -/
def strictIso (h : L.P.Fixed H) (f : A.completion h ⟶ B.completion h)
    (v : ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))) :
    A.original.rigid ⟶ B.original.rigid where
  iso := returned h f
  fixed := returned_fixed h f
  vertical x := by
    let k : Vertical p (X x) := ⟨f.fst.iso.app (Shape.vertex K x), Aut.ext (v x)⟩
    exact map_arrow (((B.theta x)⁻¹ * k) * A.theta x)

end Moved
end SHIGURE.Ariadne
