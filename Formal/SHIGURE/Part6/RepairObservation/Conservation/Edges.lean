import Formal.SHIGURE.Part6.RepairObservation.Conservation.Table
import Formal.SHIGURE.Part4.Ariadne.AffineDiffCoordinates

/-! # Counting the named frozen edges in the affine examples

## Implementation notes

The original kernel identification of Theorem 11.13 supplies each
factor. The cardinalities use the candidate names, so repeated visits
to the same edge do not add a coordinate.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open Quiver AffineTower
variable {I : Type*} (a b : I) (ne : a ≠ b) (all : ∀ i : I, i = a ∨ i = b)

include ne all in
/-- Both named candidates are frozen at the empty scope. -/
theorem two_frozen : Nat.card {i : I // i ∉ (∅ : Set I)} = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨a, by simp⟩, ⟨b, by simp⟩, fun e => ne (congrArg Subtype.val e), ?_⟩
  exact Set.eq_univ_of_forall fun i => (all i.val).imp Subtype.ext Subtype.ext

include ne all in
/-- Allowing one candidate leaves only the other one frozen. -/
theorem one_frozen : Nat.card {i : I // i ∉ ({a} : Set I)} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨b, ne.symm⟩, fun i => Subtype.ext ((all i.val).resolve_left i.property)⟩

/-- No candidate is frozen at the full scope. -/
theorem none_frozen (I : Type*) : Nat.card {i : I // i ∉ (Set.univ : Set I)} = 0 := by
  letI : IsEmpty {i : I // i ∉ (Set.univ : Set I)} :=
    ⟨fun i => i.property (Set.mem_univ i.val)⟩
  exact Nat.card_eq_zero.mpr (.inl inferInstance)

universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  (L : Layout K) (T : Edge V → A ≃ᵃ[k] A)

/-- All scoped edge groups of the finite affine presentation are finite. -/
theorem finite_edges [Finite A] (fin : K.IsFinite) (S : Set L.Candidate) :
    Finite (L.C1 (selection T T) S) := by
  letI : Finite (Edge V) := fin.edges
  letI : Finite (selection T T).C1 :=
    Finite.of_injective _ (arrays T T (fun e : Edge V => e.2.1)).injective
  exact inferInstance

/-- The value group has one coefficient factor per named frozen edge. -/
theorem affine_values [Finite (Edge V)] (S : Set L.Candidate) :
    Nat.card (Values L S (selection T T)) = Nat.card A ^ Nat.card (Frozen L S) :=
  (Nat.card_congr (arrays T T (fun e : Frozen L S => e.val.val.2.1)).toEquiv).trans Nat.card_fun

/-- The same four frozen orders cover the scalar, path and plane examples. -/
theorem four_values (fin : K.IsFinite) (a b : L.Candidate)
    (ne : a ≠ b) (all : ∀ e, e = a ∨ e = b) {n : ℕ} (card : Nat.card A = n) :
    four a b (fun S => Nat.card (Values L S (selection T T))) = (n ^ 2, n, n, 1) := by
  letI : Finite (Edge V) := fin.edges
  dsimp only [four]
  rw [affine_values, affine_values, affine_values, affine_values, card]
  rw [show Nat.card (Frozen L ∅) = 2 from two_frozen a b ne all,
    show Nat.card (Frozen L {a}) = 1 from one_frozen a b ne all,
    show Nat.card (Frozen L {b}) = 1 from one_frozen b a ne.symm (fun e => (all e).symm),
    show Nat.card (Frozen L Set.univ) = 0 from none_frozen L.Candidate, pow_one, pow_zero]

end SHIGURE.Ariadne.Conservation
