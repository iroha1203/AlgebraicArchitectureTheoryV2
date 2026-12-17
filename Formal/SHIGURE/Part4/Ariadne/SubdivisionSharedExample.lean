import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedRead
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivExample

/-! # Why the new segment is excluded from sharing in Theorem 11.12 -/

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
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Reading the first segment distinguishes repairs that have
identical contractions. Thus the strictly preserved projection
cannot in general include that segment. -/
theorem segment_distinguishes (A : Repair H L S) (a : F.Mid) (ha : a ≠ 0) :
    ∃ U V : Repair (F.frame H) (layout e L) (scope e L h S),
      (F.shrink L h S H).obj U = (F.shrink L h S H).obj V ∧
      U.coord (first e) ≠ V.coord (first e) := by
  let P := F.repairPair L h S H
  refine ⟨P.symm (A, ⟨a⟩), P.symm (A, ⟨0⟩), ?_, ?_⟩
  · exact (congrArg Prod.fst (P.apply_symm_apply (A,⟨a⟩))).trans
      (congrArg Prod.fst (P.apply_symm_apply (A,⟨0⟩))).symm
  · intro he
    exact ha ((F.pairBackward_segments L h S H A a).1.symm.trans
      (he.trans (F.pairBackward_segments L h S H A 0).1))

end Factor

/-- In the two-loop model the old vertex and first loop may be
shared. Adding the first segment of the other loop to the readings
breaks their invariance under contraction. -/
theorem loop_distinguishes (G : Type w) [CommGroup G] [Nontrivial G] :
    let H := ReferenceExample.frame (1 : G)
    let F := unitFactor H (loop true)
    let h := (eligible true).mpr rfl
    ∃ U V : Repair (F.frame H) (layout (loop true) sample) (scope (loop true) sample h ∅),
      (F.shrink sample h ∅ H).obj U = (F.shrink sample h ∅ H).obj V ∧
      U.coord (first (loop true)) ≠ V.coord (first (loop true)) := by
  intro H F h
  obtain ⟨A,_,ha⟩ := loop_change G
  exact F.segment_distinguishes sample h ∅ H ((F.shrink sample h ∅ H).obj A)
    _ ha

end SHIGURE.Ariadne.Subdivision
