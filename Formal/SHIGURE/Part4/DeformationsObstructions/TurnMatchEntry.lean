import Formal.SHIGURE.Part4.DeformationsObstructions.TurnMatchData

/-! # Equality of the actual operations at a shared vertex -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech
variable [LinearOrder I] {U : I → Set (V ⊕ E)}
variable {G : Graph V E} {c : E → ZMod m}

/-- A value of an original index gives membership for the degree-zero tuple. -/
theorem point_mem {z : V ⊕ E} {i : I} (h : z ∈ U i) :
    z ∈ (overlap U (point i)).val := fun _ => h

/-- Read both faces of a strictly increasing pair at a common vertex. -/
theorem ordered_entry {p : G.Families c U} (a : G.Agrees c p) {i j : I}
    (h : i < j) (v : V) (hi : Sum.inl v ∈ U i) (hj : Sum.inl v ∈ U j) :
    entry p (point i) v (point_mem hi) = entry p (point j) v (point_mem hj) := by
  have hv : Sum.inl v ∈ (overlap U (pair h)).val := by
    intro k
    change Sum.inl v ∈ U (if k = 0 then i else j)
    split <;> assumption
  have e := congrArg (fun x : G.State c (overlap U (pair h)).val => x.val ⟨v,hv⟩) (a (pair h))
  exact (entry_eq p (pair_one h).symm v _ (face_le U (pair h) 1 hv)).trans
    (e.symm.trans (entry_eq p (pair_zero h) v (face_le U (pair h) 0 hv) _))

/-- Ordered pairs suffice, including the case of repeated cover members. -/
theorem common_entry {p : G.Families c U} (a : G.Agrees c p) (s t : Simplex I 0)
    (v : V) (hs : Sum.inl v ∈ (overlap U s).val) (ht : Sum.inl v ∈ (overlap U t).val) :
    entry p s v hs = entry p t v ht := by
  obtain ⟨i,rfl⟩ := point.surjective s
  obtain ⟨j,rfl⟩ := point.surjective t
  rcases lt_trichotomy i j with h|h|h
  · exact ordered_entry a h v (hs 0) (ht 0)
  · subst j; rfl
  · exact (ordered_entry a h v (ht 0) (hs 0)).symm

end Graph
end SHIGURE.Rotation
