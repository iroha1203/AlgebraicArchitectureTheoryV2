import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateRestriction

/-! # Strict pairwise matching of permutation families in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech
variable [LinearOrder I] {U : I → Set (V ⊕ E)}
variable (G : Graph V E) (c : E → ZMod m)

/-- A state on each member of the given family, retaining repetitions. -/
abbrev Families (U : I → Set (V ⊕ E)) :=
  ∀ s : Simplex I 0, G.State c (overlap U s).val

/-- Both restrictions have equal vertex operations, with no change of coordinates. -/
def Agrees (p : G.Families c U) : Prop :=
  ∀ s : Simplex I 1,
    G.cut c (face_le U s 0) (p (face s 0)) = G.cut c (face_le U s 1) (p (face s 1))

/-- Restrict a state on the entire graph. -/
def onRegion (A : Region U) : G.State c Set.univ → G.State c A.val :=
  G.cut c (Set.subset_univ _)

/-- The map to the matching subtype, with the same components as Theorem 12.5. -/
def collect (U : I → Set (V ⊕ E)) (x : G.State c Set.univ) :
    {p : G.Families c U // G.Agrees c p} :=
  ⟨fun s => G.onRegion c (overlap U s) x,fun _ => rfl⟩

variable {G c}

/-- Extract an entry at a vertex common to two members. -/
def entry (p : G.Families c U) (s : Simplex I 0) (v : V)
    (h : Sum.inl v ∈ (overlap U s).val) : rotations m := (p s).val ⟨v,h⟩

/-- A different description of the index does not change the selected operation. -/
theorem entry_eq (p : G.Families c U) {a b : Simplex I 0} (h : a = b) (v : V)
    (ha : Sum.inl v ∈ (overlap U a).val) (hb : Sum.inl v ∈ (overlap U b).val) :
    entry p a v ha = entry p b v hb := by subst b; rfl

end Graph
end SHIGURE.Rotation
