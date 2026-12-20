import Formal.SHIGURE.Part6.RepairObservation.Regular.Equations

/-! # The relative target of the regular repair equation

## Implementation notes

A path in the fixed part sees no selected translations. This gives zero
rows of the differential over the original ring. The corresponding
entries of the right hand side vanish on the known input fiber. Removing
these rows recovers the coordinates on the relative face space in (21.1)
without affecting any solution.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network RepairCharts Quiver
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V} {x y : V}
  {R U I N A J : Type*} [CommRing R] [CommRing U]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)]
  (D : Data R I N A J K) (B : Layout K) (S : Set B.Candidate)

/-- Delete the fixed-face rows from both sides of the repair equation,
retaining all its input conditions and observation rows. -/
def relative : Equations R (Rows I A B) N (↥(B.P.facesᶜ) × A) (Columns A B S) J where
  L := (D.equations B S).L
  s := (D.equations B S).s
  B := (D.equations B S).B.submatrix (fun p => (p.1.val,p.2)) id
  b p := (D.equations B S).b (p.1.val,p.2)
  D := (D.equations B S).D.submatrix (fun p => (p.1.val,p.2)) id
  O := (D.equations B S).O

/-- Relative matrices are regular under the same coefficient changes. -/
theorem relative_map (φ : R →+* U) :
    (D.change φ).relative B S = (D.relative B S).map φ := by
  unfold relative
  rw [D.equations_map]
  rfl

/-- The known fiber conditions annul every fixed entry of the affine
right hand side, even when its two terms do not vanish separately. -/
theorem rhs_fixed (v : N → R) (hv : D.Valid B v) (f : K.F) (hf : f ∈ B.P.faces) (a : A) :
    ((D.equations B S).b + (D.equations B S).B *ᵥ v) (f,a) = 0 := by
  have h := congrFun (D.rhs_apply v) f
  rw [Pi.neg_apply, hv.2.1 f hf, neg_zero] at h
  exact congrFun h a

variable [DecidablePred (· ∈ enabled B S)]

omit [DecidableEq N] [Fintype (Edge V)] [DecidableEq (Edge V)] in
/-- Every occurrence of an edge in a fixed path has correction zero. -/
theorem translation_fixed (h : Columns A B S → R) (p : Path x y)
    (hp : Along B.P.edges p) :
    translation D.network.M p (spread B S R A h) = 0 := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    rw [translation_cons, ih hp.1, map_zero, zero_add]
    exact spread_zero B S h _ (fixed_disabled B S _ hp.2)

variable [Fintype ↥(enabled B S)]

/-- The differential takes values in the relative face space. -/
theorem selected_fixed (h : Columns A B S → R) (f : K.F)
    (hf : f ∈ B.P.faces) (a : A) : ((D.equations B S).D *ᵥ h) (f,a) = 0 := by
  have e := congrFun (D.selected_apply B S h) f
  have hp := (B.P.face f hf).2.2
  rw [faceMap_apply, D.translation_fixed B S h _ hp.1,
    D.translation_fixed B S h _ hp.2, sub_zero] at e
  exact congrFun e a

/-- For every known input the relative and full matrices have precisely
the same corrections, including when the solution set is empty. -/
theorem relative_iff (v : N → R) (hv : D.Valid B v) (h : Columns A B S → R) :
    (D.relative B S).D *ᵥ h = (D.relative B S).b + (D.relative B S).B *ᵥ v ↔
      (D.equations B S).D *ᵥ h = (D.equations B S).b + (D.equations B S).B *ᵥ v := by
  constructor
  · intro e
    funext i
    rcases i with ⟨f,a⟩
    by_cases hf : f ∈ B.P.faces
    · rw [D.selected_fixed B S h f hf, D.rhs_fixed B S v hv f hf]
    · exact congrFun e (⟨f,hf⟩,a)
  · intro e
    exact funext fun p => congrFun e (p.1.val,p.2)

end SHIGURE.Ariadne.Regular.Data
