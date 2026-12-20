import Formal.SHIGURE.Part4.Ariadne.RepairInclusion
import Formal.SHIGURE.Part4.Ariadne.RegionalData
import Formal.SHIGURE.Part4.Ariadne.PatchComposition

/-! # Restriction of the comparison in Proposition 21.2

## Implementation notes

The native local groupoids in Theorem 11.6 use a common ambient groupoid
for all scopes. Membership of the restricted repair in the given scope is
the separate `Regional.Allowed` test. We check this condition and its
translation on local coordinates. Direct restriction of the edge and
vertex arrays gives one side of the square. The other side restricts
actual lifts and comparisons, then solves on the piece.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver Piece
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}

variable {R : Selection p q X} (H : Frame K R) (L : Layout K)
  (S : Set L.Candidate) (U : Closed K)

/-- Restriction of the independent repairs with their actual morphisms.
The ambient local model stores the reference operation off the piece. -/
def restrictRepairs : Repair H L S ⥤ LocalRepair H L.P U :=
  repairInclusion L H (Set.subset_univ S) ⋙ Patch.project H L U

/-- The projection keeps the prescribed equality on every retained
forbidden candidate, at the original scope. -/
theorem restrictRepairs_allowed (a : Repair H L S) :
    Regional.Allowed L S ((restrictRepairs H L S U).obj a) := by
  intro e he hn
  exact (LocalRepair.ofGlobal_op ((repairInclusion L H (Set.subset_univ S)).obj a)
    U ⟨e.val, he⟩).trans (a.forbidden e hn)

/-- On the local groupoid the restricted scope is exactly the same
zero test on retained candidates as in equation (21.1). -/
theorem local_allowed_iff (a : LocalRepair H L.P U) :
    Regional.Allowed L S a ↔
      ∀ (e : L.Candidate) (he : e.val ∈ U.edges), e ∉ S →
        a.solve.h.val ⟨e.val, he⟩ = 0 := by
  have eq (e : L.Candidate) : a.op e.val = R.base e.val ↔ a.coord e.val = 0 := by
    rw [← R.adjusted_eq_base, a.adjusted_coord]
  exact ⟨fun h e he hn => (eq e).mp (h e he hn), fun h e he hn => (eq e).mpr (h e he hn)⟩

/-- A local reidentification preserves the permission set exactly when
its differential vanishes on the forbidden edges in the piece. This
retains the entire kernel of the local differential. -/
theorem local_allowed_labels {a b : LocalRepair H L.P U}
    (ha : Regional.Allowed L S a) (u : a.solve ⟶ b.solve) :
    Regional.Allowed L S b ↔
      ∀ (e : L.Candidate) (he : e.val ∈ U.edges), e ∉ S →
        (LocalKernel.d0 L.P U R u.value).val ⟨e.val, he⟩ = 0 := by
  rw [local_allowed_iff H L S U]
  refine forall_congr' fun e => forall_congr' fun he => forall_congr' fun hn => ?_
  rw [u.target, AddSubgroup.coe_add, Pi.add_apply,
    (local_allowed_iff H L S U a).mp ha e he hn, zero_add]

/-- The other projection acts directly on cochains in degrees one and zero. -/
def restrictSolutions : Solution H L S ⥤ LocalSolution H L.P U where
  obj a := LocalSolution.ofGlobal ((solutionInclusion L H (Set.subset_univ S)).obj a) U
  map {x y} f := {
    value := LocalKernel.cut0 L.P U R ⟨f.b.val, f.b.property.1⟩
    target := by
      apply Subtype.ext
      change U.cut1 R y.h.val = U.cut1 R x.h.val + U.d0 R (U.cut0 R f.b.val)
      rw [U.d0_cut, ← map_add]
      exact congrArg (U.cut1 R) (congrArg Subtype.val f.target)
  }
  map_id _ := LocalTranslation.ext (Subtype.ext rfl)
  map_comp _ _ := LocalTranslation.ext (Subtype.ext rfl)

/-- The native comparison square on closed subpresentations commutes
on every object, every reidentification, and their compositions. -/
theorem solve_restrict :
    restrictRepairs H L S U ⋙ LocalRepair.solveFunctor H L.P U =
      solveFunctor H L S ⋙ restrictSolutions H L S U := by
  refine CategoryTheory.Functor.ext (fun a =>
    LocalRepair.solve_ofGlobal ((repairInclusion L H (Set.subset_univ S)).obj a) U) ?_
  intro x y f
  apply LocalTranslation.ext
  rw [LocalTranslation.comp_value, LocalTranslation.comp_value,
    LocalTranslation.eqToHom_value, LocalTranslation.eqToHom_value, zero_add, add_zero]
  rfl

/-- Restriction preserves the same operations and labels for any nested
pair of closed parts, independently of the selected scope. -/
theorem restrictRepairs_comp {U W : Closed K} (i : U.Sub W) :
    restrictRepairs H L S W ⋙ Patch.restrict H L.P i = restrictRepairs H L S U :=
  congrArg (fun f => repairInclusion L H (Set.subset_univ S) ⋙ f)
    (Patch.project_comp H L i)

/-- Projection of actual repairs agrees for any inclusion of scopes. -/
theorem restrictRepairs_scope {S T : Set L.Candidate} (i : S ⊆ T) :
    repairInclusion L H i ⋙ restrictRepairs H L T U = restrictRepairs H L S U := rfl

/-- The coordinate projections agree under the same scope inclusions. -/
theorem restrictSolutions_scope {S T : Set L.Candidate} (i : S ⊆ T) :
    solutionInclusion L H i ⋙ restrictSolutions H L T U = restrictSolutions H L S U := rfl

end SHIGURE.Ariadne.InputFamily
