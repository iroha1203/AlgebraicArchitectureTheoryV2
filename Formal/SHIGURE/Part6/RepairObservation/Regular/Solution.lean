import Formal.SHIGURE.Part6.RepairObservation.Regular.Equations
import Formal.SHIGURE.Part6.RepairObservation.Network.Defect
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # From a regular solution to every native correction

## Implementation notes

The label equivalence of Theorem 11.13 identifies the given state
coordinates with the original vertical automorphisms at each vertex.
Extension by zero and restriction to the selected edges are inverse on
the entire scoped cochain group. No reference solution or valid origin
is used in this identification.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network AffineTower
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {k I N A J : Type*} [Field k] [Fintype A] [DecidableEq A] [Fintype N]
  (D : Data k I N A J K) (B : Layout K) (S : Set B.Candidate)
  [DecidablePred (· ∈ enabled B S)]
  (L : Edge V → (A → k) ≃ᵃ[k] (A → k)) (v : N → k)

local notation "R" => selection L (D.network.ref v)

/-- Lift a selected coordinate vector to a cochain in the projection kernels. -/
def cochain (h : Columns A B S → k) : B.C1 R S := by
  let c : (R).C1 := fun e =>
    (label L (D.network.ref v) e.2.1).symm (spread B S k A h e)
  have hz (e : Edge V) (he : e ∉ enabled B S) : c e = 0 := by
    dsimp only [c]
    rw [spread_zero B S _ _ he, map_zero]
  refine ⟨c, ?_, fun e he => hz e.val (forbidden_disabled B S e he)⟩
  change B.P.cut1 R c = 0
  exact funext fun e => hz e.val (fixed_disabled B S e.val e.property)

/-- Recover every original label including the zeros outside the selector. -/
theorem labels_cochain (h : Columns A B S → k) :
    D.network.edgeLabels L v (D.cochain B S L v h).val = spread B S k A h :=
  funext fun e => (label L (D.network.ref v) e.2.1).apply_symm_apply _

/-- The complete coordinate identification, including forbidden and fixed edges. -/
def coordinates : (Columns A B S → k) ≃ B.C1 R S where
  toFun := D.cochain B S L v
  invFun x p := D.network.edgeLabels L v x.val p.1.val p.2
  left_inv h := by
    funext p
    change D.network.edgeLabels L v (D.cochain B S L v h).val p.1.val p.2 = _
    rw [D.labels_cochain B S L v, spread_apply]
  right_inv x := by
    apply Subtype.ext
    funext e
    apply (label L (D.network.ref v) e.2.1).injective
    change D.network.edgeLabels L v (D.cochain B S L v _).val e =
      D.network.edgeLabels L v x.val e
    rw [D.labels_cochain B S]
    by_cases he : e ∈ enabled B S
    · funext a
      exact spread_apply B S (fun p => D.network.edgeLabels L v x.val p.1.val p.2) ⟨e,he⟩ a
    · rw [spread_zero B S _ _ he]
      have hz : x.val e = 0 := by
        rcases disabled_cases B S e he with hf | ⟨c,hc,rfl⟩
        · exact congrFun (show B.P.cut1 R x.val = 0 from x.property.1) ⟨e,hf⟩
        · exact x.property.2 c hc
      rw [Primitives.edgeLabels, hz, map_zero]

variable [DecidableEq N] [Fintype (Edge V)] [DecidableEq (Edge V)]
  [Fintype ↥(enabled B S)] (h : D.Aligned)

/-- Equation (21.9) on the chosen coordinates is the native equation
of Theorem 11.5 on the corresponding scoped cochain. -/
theorem native_iff (x : Columns A B S → k) :
    (D.equations B S).D *ᵥ x = (D.equations B S).b + (D.equations B S).B *ᵥ v ↔
      (R).d1 K (D.coordinates B S L v x).val = -(D.network.actual L h v).delta := by
  rw [D.solution_iff B S, ← D.labels_cochain B S L v x]
  have hf (f : K.F) :
      ((R).d1 K (D.cochain B S L v x).val) f = (-(D.network.actual L h v).delta) f ↔
      faceMap D.network.M K (D.network.edgeLabels L v (D.cochain B S L v x).val) f =
        (-D.network.delta v) f := by
    rw [← (label L (D.network.ref v) (K.tgt f)).injective.eq_iff,
      D.network.differential_label, Pi.neg_apply, map_neg, D.network.actual_delta]
    rfl
  exact ⟨fun e => funext fun f => (hf f).mpr (congrFun e f),
    fun e => funext fun f => (hf f).mp (congrFun e f)⟩

/-- The full matrix solution set, including possibly empty fibers. -/
abbrev Answers :=
  {x : Columns A B S → k //
    (D.equations B S).D *ᵥ x = (D.equations B S).b + (D.equations B S).B *ᵥ v}

/-- Mutual recovery of matrix solutions and actual scoped solutions. -/
def solutionEquiv :
    D.Answers B S v ≃ Solution (D.network.actual L h v) B S where
  toFun x := ⟨D.coordinates B S L v x.val, (D.native_iff B S L v h x.val).mp x.property⟩
  invFun y := ⟨(D.coordinates B S L v).symm y.h, by
    rw [D.native_iff B S L v h, Equiv.apply_symm_apply]
    exact y.equation⟩
  left_inv x := Subtype.ext ((D.coordinates B S L v).symm_apply_apply _)
  right_inv y := Solution.ext ((D.coordinates B S L v).apply_symm_apply _)

end SHIGURE.Ariadne.Regular.Data
