import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearCollapse

/-! # The always allowed block of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]

variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (L : Layout K) (h : e ∈ L.always)

/-- When no candidate is permitted, the contraction of Theorem 11.12
is defined on the columns of the two always allowed blocks. -/
def freeColumns :
    Demand.scope k (layout e L) F.selection ∅ →ₗ[k] Demand.scope k L R ∅ :=
  ((F.contractEdges k lin L h).comp
    (Demand.scope k (layout e L) F.selection ∅).subtype).codRestrict _ fun a => by
      apply (Demand.mem_scope k L R _ _).mpr
      apply (F.scoped_edges L h ∅ _).mp
      rw [scope, Set.image_empty]
      exact (Demand.mem_scope k (layout e L) _ _ _).mp a.property

/-- Any first segment label can occur in a preimage of any old array. -/
theorem freeColumns_lift (a : Demand.scope k L R ∅) (z : F.Mid) :
    ∃ b, F.freeColumns k lin L h b = a ∧ b.val.val (first e) = z := by
  have ht := (F.scoped_edges L h ∅ (F.expand a.val.val z)).mpr (by
    rw [F.collapse_expand]
    exact (Demand.mem_scope k L R _ _).mp a.property)
  rw [scope, Set.image_empty] at ht
  exact ⟨⟨⟨F.expand a.val.val z, ht.1⟩, ht.2⟩,
    Subtype.ext (Subtype.ext (F.collapse_expand _ _)), rfl⟩

/-- Contracting the always allowed block is surjective. -/
theorem freeColumns_surjective : Function.Surjective (F.freeColumns k lin L h) := by
  intro a
  obtain ⟨b,hb,_⟩ := F.freeColumns_lift k lin L h a 0
  exact ⟨b,hb⟩

/-- Theorem 11.12. In the common face coordinates the new matrix is
the product of the old matrix with the surjective column contraction. -/
theorem block_eq :
    Demand.D k (layout e L) F.selection (F.linear k lin) =
      (F.faceLine k L).toLinearMap.comp
        ((Demand.D k L R lin).comp (F.freeColumns k lin L h)) :=
  LinearMap.ext fun a => F.contract_square k lin L h a.val

include h in
/-- The two always allowed images coincide in the common face space. -/
theorem block_range :
    LinearMap.range (Demand.D k (layout e L) F.selection (F.linear k lin)) =
      (LinearMap.range (Demand.D k L R lin)).map (F.faceLine k L).toLinearMap := by
  rw [F.block_eq k lin L h, LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (F.freeColumns_surjective k lin L h), Submodule.map_top]

end Factor

end SHIGURE.Ariadne.Subdivision
