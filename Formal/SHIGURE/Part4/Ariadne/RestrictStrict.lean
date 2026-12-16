import Formal.SHIGURE.Part4.Ariadne.RestrictDiagram
import Formal.SHIGURE.Part4.Ariadne.RigidGroupoid

/-! # Equality on the entire fixed diagram in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace Rigid
variable (A : Rigid H L S) (h : L.P.Fixed H)

/-- Every generator of the fixed shape has its reference value. -/
theorem restrict_edge (e : Edge L.P.Point) :
    (L.P.index ⋙ A.diagram).map (Shape.edge L.P.skeleton e) =
      (L.P.fixedDiagram H h).map (Shape.edge L.P.skeleton e) := by
  change A.diagram.map (L.P.index.map (Shape.edge L.P.skeleton e)) = _
  rw [L.P.index_edge, A.toCoreDiagram.diagram_edge, L.P.fixedDiagram_edge]
  exact A.fixed _ e.2.2.property

/-- The comparison isomorphism on the fixed shape agrees in both orientations. -/
theorem restrict_comparison (f : L.P.skeleton.F) :
    (L.P.index ⋙ A.diagram).mapIso (Shape.comparison L.P.skeleton f) =
      (L.P.fixedDiagram H h).mapIso (Shape.comparison L.P.skeleton f) := by
  change A.diagram.mapIso (L.P.index.mapIso (Shape.comparison L.P.skeleton f)) = _
  rw [L.P.index_comparison, A.toCoreDiagram.diagram_comparison, L.P.fixedDiagram_comparison]

/-- The restriction of the actual diagram is the whole specified fixed functor. -/
theorem restrict_eq : L.P.index ⋙ A.diagram = L.P.fixedDiagram H h := by
  refine Shape.functor_ext rfl ?_
  intro x y e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  cases e with
  | edge e => exact A.restrict_edge h ⟨_, _, e⟩
  | forward f => exact congrArg Iso.hom (A.restrict_comparison h f)
  | backward f => exact congrArg Iso.inv (A.restrict_comparison h f)

/-- The strict identification used for the completion in Definition 8.11. -/
def identification : L.P.index ⋙ A.diagram ≅ L.P.fixedDiagram H h :=
  eqToIso (A.restrict_eq h)

/-- In strict coordinates the identification is the identity at every retained vertex. -/
theorem identification_app (x : L.P.Point) :
    (A.identification h).hom.app (Shape.vertex L.P.skeleton x) = 𝟙 (X x.val) := by
  change (eqToHom (A.restrict_eq h)).app _ = _
  rw [eqToHom_app]
  rfl

end Rigid
end SHIGURE.Ariadne
