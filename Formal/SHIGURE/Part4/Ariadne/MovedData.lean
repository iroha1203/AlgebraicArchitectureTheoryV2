import Formal.SHIGURE.Part4.Ariadne.RigidComparison

/-! # The recorded diagram of Proposition 11.5a

## Implementation notes

Keep the repair and its actual natural isomorphism to the new diagram.
There is no pointwise equality constraint on the new forbidden edges.
Their conjugation formula will follow from naturality. Comparisons are
pairs with a commuting square, so that recovering either component is
a theorem about the independently specified arrows.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


/-- A repair and a presentation obtained by changing the vertex identifications. -/
structure Moved (H : Frame K R) (L : Layout K) (S : Set L.Candidate) where
  /-- The actual repair. -/
  original : Repair H L S
  /-- The second diagram has the same projected operations. -/
  shownDiagram : CoreDiagram H
  /-- The comparison of actual functors. -/
  changeIso : original.rigid.diagram ≅ shownDiagram.diagram
  /-- Components of this isomorphism belong to the projection kernel. -/
  vertical : ∀ x : V, p.map (changeIso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))

/-- The two comparisons and the commuting square of Proposition 11.5a. -/
structure MovedHom (A B : Moved H L S) where
  /-- A reidentification of the original repairs. -/
  beta : A.original ⟶ B.original
  /-- A comparison of the displayed diagrams. -/
  gamma : A.shownDiagram.diagram ≅ B.shownDiagram.diagram
  /-- The two routes through the recorded isomorphisms coincide. -/
  square : A.changeIso ≪≫ gamma = beta.rigid.iso ≪≫ B.changeIso

/-- Strictly fixed diagrams give records with identity change. -/
def Repair.record (A : Repair H L S) : Moved H L S where
  original := A
  shownDiagram := A.rigid.toCoreDiagram
  changeIso := Iso.refl _
  vertical x := p.map_id (X x)

/-- The comparison with no change of records. -/
def Reident.record {A B : Repair H L S} (f : A ⟶ B) : MovedHom A.record B.record where
  beta := f
  gamma := f.rigid.iso
  square := (Iso.refl_trans _).trans (Iso.trans_refl _).symm

end SHIGURE.Ariadne
