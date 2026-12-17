import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearCollapse

/-! # Permitted columns under subdivision in §11.8, Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (L : Layout K) (h : e ∈ L.always)

/-- Theorem 11.12. Since the split edge is always allowed, setting the
first correction to zero lifts every permitted array through `contractEdges`. -/
theorem contract_scope (S : Set L.Candidate) :
    (Demand.scope k (layout e L) F.selection (scope e L h S)).map
      (F.contractEdges k lin L h) = Demand.scope k L R S := by
  apply Submodule.ext
  intro a
  rw [Submodule.mem_map, Demand.mem_scope k L R S a]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (F.scoped_edges L h S b.val).mp
      ((Demand.mem_scope k (layout e L) F.selection _ b).mp hb)
  · intro ha
    have hb := (F.scoped_edges L h S (F.expand a.val 0)).mpr (by
      rw [F.collapse_expand]
      exact ha)
    exact ⟨⟨F.expand a.val 0, hb.1⟩, hb.2, Subtype.ext (F.collapse_expand a.val 0)⟩

/-- Theorem 11.12. With linear transport as in Theorem 11.8, the face
identification preserves the image of the permitted columns for every scope. -/
theorem image_scope (S : Set L.Candidate) :
    Demand.image k (layout e L) F.selection (F.linear k lin) (scope e L h S) =
      (Demand.image k L R lin S).map (F.faceLine k L).toLinearMap := by
  have square : Space.globalD1 k (F.linear k lin) (layout e L).P =
      (F.faceLine k L).toLinearMap.comp
        ((Space.globalD1 k lin L.P).comp (F.contractEdges k lin L h)) :=
    LinearMap.ext (F.contract_square k lin L h)
  change (Demand.scope k (layout e L) F.selection (scope e L h S)).map
      (Space.globalD1 k (F.linear k lin) (layout e L).P) =
    ((Demand.scope k L R S).map (Space.globalD1 k lin L.P)).map (F.faceLine k L).toLinearMap
  rw [square, Submodule.map_comp, Submodule.map_comp, F.contract_scope]

end Factor

end SHIGURE.Ariadne.Subdivision
