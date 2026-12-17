import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandSlot

/-! # All candidate sums in Theorem 11.12 -/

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

/-- Each single image is taken to the image with the same candidate name. -/
theorem candidate_range (d : L.Candidate) :
    (LinearMap.range (Demand.B k L R lin d)).map (F.quotientLine k lin L h).toLinearMap =
      LinearMap.range (Demand.B k (layout e L) F.selection (F.linear k lin) (candidate e L h d)) := by
  rw [← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext (F.quotient_candidate k lin L h d))

/-- Even for infinite candidate families, the algebraic sum of their
images is unchanged under the canonical quotient identification. -/
theorem quotient_available (S : Set L.Candidate) :
    (Demand.available k L R lin S).map (F.quotientLine k lin L h).toLinearMap =
      Demand.available k (layout e L) F.selection (F.linear k lin) (scope e L h S) := by
  unfold Demand.available scope
  rw [iSup_image]
  simp only [Submodule.map_iSup, F.candidate_range]

/-- The same scopes pass the linear demand test, including the empty
scope and the case of a demand already met by always allowed edges. -/
theorem test_iff {H : Frame K R} (hf : L.P.Fixed H) (S : Set L.Candidate) :
    Demand.demand k (layout e L) F.selection (F.linear k lin) ((F.fixed_iff H L.P).mpr hf) ∈
      Demand.available k (layout e L) F.selection (F.linear k lin) (scope e L h S) ↔
    Demand.demand k L R lin hf ∈ Demand.available k L R lin S := by
  rw [← F.quotient_available, ← F.quotient_demand k lin L h hf, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

end Factor

end SHIGURE.Ariadne.Subdivision
