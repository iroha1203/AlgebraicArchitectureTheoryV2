import Formal.SHIGURE.Part6.RepairObservation.Regular.Solution
import Formal.SHIGURE.Part4.Ariadne.RepairInverse

/-! # Actual repairs and their reidentifications in Proposition 21.13

## Implementation notes

The inverse of Theorem 11.5 restores the original lifts as well as the
operations. It applies the computed present-input corrections to the
reference operations at that input. The translation labels are retained
on all morphisms, including those acting trivially on objects.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network AffineTower CategoryTheory
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {k I N A J : Type*} [Field k] [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)] (D : Data k I N A J K)
  (B : Layout K) (S : Set B.Candidate) [DecidablePred (· ∈ enabled B S)]
  [Fintype ↥(enabled B S)] (L : Edge V → (A → k) ≃ᵃ[k] (A → k)) (v : N → k) (h : D.Aligned)

local notation "R" => selection L (D.network.ref v)
local notation "Ω" => D.solutionEquiv B S L v h

/-- The bijective realization of the computed solutions as actual repairs. -/
def repairs : D.Answers B S v ≃ Repair (D.network.actual L h v) B S :=
  (Ω).trans (repairEquiv _ _ _).symm

local notation "Ξ" => D.repairs B S L v h

/-- Extracting the retained cochain returns the original scoped solution. -/
theorem repairs_solve (x : D.Answers B S v) : ((Ξ) x).solve = (Ω) x :=
  Solution.solve_realize _

/-- A repair exists precisely when the original matrix equation is solvable. -/
theorem repair_iff : Nonempty (Repair (D.network.actual L h v) B S) ↔
    ∃ d, (D.equations B S).D *ᵥ d = (D.equations B S).b + (D.equations B S).B *ᵥ v := by
  rw [← (Ξ).nonempty_congr]
  exact nonempty_subtype

/-- The actual lift at an edge is multiplied by the indicated kernel element. -/
theorem restored_lift (x : D.Answers B S v) (e : Edge V) :
    ((Ξ) x).lift e = (R).iota ((D.cochain B S L v x.val).val e) * (R).lift e := rfl

/-- On every state the operation is postcomposition by the computed
translation, as in the final formula of Proposition 21.13. -/
theorem restored_edge (x : D.Answers B S v) (e : Edge V) (a : A → k) :
    (show (A → k) ≃ᵃ[k] (A → k) from ((Ξ) x).op e) a =
      spread B S k A x.val e + D.network.edge v e a := by
  change (show (A → k) ≃ᵃ[k] (A → k) from (R).base e ≫
    (R).act ((D.cochain B S L v x.val).val e)) a = _
  rw [AffineTower.base, AffineTower.action, ← D.network.ref_apply]
  exact congrArg (· + D.network.ref v e a) (congrFun (D.labels_cochain B S L v x.val) e)

/-- Reidentifications are exactly the translations by allowed vertex
cochains. Realization and extraction retain all their labels. -/
def reidentifications (x y : D.Answers B S v) :
    ((Ξ) x ⟶ (Ξ) y) ≃ ((Ω) x ⟶ (Ω) y) where
  toFun f := ⟨(Reident.translate f).b, by
    have ht := (Reident.translate f).target
    exact (congrArg Solution.h (D.repairs_solve B S L v h y)).symm.trans
      (ht.trans (congrArg (· + _) (congrArg Solution.h (D.repairs_solve B S L v h x))))⟩
  invFun := Translation.realize
  left_inv _ := Reident.ext fun _ => rfl
  right_inv _ := Translation.ext (Subtype.ext rfl)

/-- The target correction is the source plus the vertex differential. -/
theorem reidentification_target (x y : D.Answers B S v) (f : (Ξ) x ⟶ (Ξ) y) :
    D.coordinates B S L v y.val =
      D.coordinates B S L v x.val + B.d0 R S (D.reidentifications B S L v h x y f).b :=
  (D.reidentifications B S L v h x y f).target

/-- Transport to a new solution by an arbitrary allowed vertex cochain
uses the very same automorphism at each vertex. -/
theorem reidentification_component (x : D.Answers B S v) (b : B.C0 R S) (i : V) :
    (Translation.realize (((Ω) x).move b)).app i = (R).vertical (b.val i) := rfl

end SHIGURE.Ariadne.Regular.Data
