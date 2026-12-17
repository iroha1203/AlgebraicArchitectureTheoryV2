import Formal.SHIGURE.Part4.Ariadne.SubdivisionDualMinimal
import Formal.SHIGURE.Part4.Ariadne.WitnessListInput

/-! # Finite permission lists under subdivision in Theorem 11.12 -/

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

/-- Theorem 11.12. The candidate equivalence for an always allowed edge
accounts for every finite scope on the subdivided presentation. -/
theorem finset_scope_surjective :
    Function.Surjective (fun S : Finset L.Candidate => S.map (candidate e L h).toEmbedding) :=
  (candidate e L h).finsetCongr.surjective

variable [∀ x, FiniteDimensional k (R.A x)] [Fintype k] [DecidableEq k]

/-- Theorem 11.12 applied to the finite dual tests of Theorem 11.8.
Both the full list of repairable scopes and its inclusion-minimal part
agree under the candidate bijection. The middle dimension is inherited. -/
theorem mem_lists_iff {H : Frame K R} (hf : L.P.Fixed H) (fin : K.IsFinite)
    (S : Finset L.Candidate) :
    letI := F.finite k
    let before := WitnessList.lists k L R lin hf fin
    let after := WitnessList.lists k (layout e L) F.selection (F.linear k lin)
      ((F.fixed_iff H L.P).mpr hf) (shape_finite e fin)
    (S.map (candidate e L h).toEmbedding ∈ after.1 ↔ S ∈ before.1) ∧
    (S.map (candidate e L h).toEmbedding ∈ after.2 ↔ S ∈ before.2) := by
  letI := F.finite k
  have oldSpec := WitnessList.lists_spec k L R lin hf fin S
  have newSpec := WitnessList.lists_spec k (layout e L) F.selection (F.linear k lin)
    ((F.fixed_iff H L.P).mpr hf) (shape_finite e fin) (S.map (candidate e L h).toEmbedding)
  have map_scope : (S.map (candidate e L h).toEmbedding : Set (layout e L).Candidate) =
      scope e L h S := Finset.coe_map (candidate e L h).toEmbedding S
  constructor
  · rw [newSpec.1, oldSpec.1, map_scope,
      Transversal.repair_iff k (layout e L) F.selection (F.linear k lin)
        ((F.fixed_iff H L.P).mpr hf) (shape_finite e fin),
      Transversal.repair_iff k L R lin hf fin]
    exact F.transversal_iff k lin L h hf S
  · rw [newSpec.2, oldSpec.2, map_scope]
    exact F.minimal_repair k lin L h hf fin S

end Factor

end SHIGURE.Ariadne.Subdivision
