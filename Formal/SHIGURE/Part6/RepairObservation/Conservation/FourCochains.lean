import Formal.SHIGURE.Part6.RepairObservation.Conservation.Frozen
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsTests

/-! # The four actual cochain coordinates of Examples 11.14 and 21.18

## Implementation notes

Read the labels at all six named edges by Theorem 11.13. The fixed
edges force two zero labels, leaving a linear chart on the four
others. The input translations are kept arbitrary throughout.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Four
open Quiver AffineTower Network
variable (x y : F)
local notation "T" => ops true x y
local notation "𝓡" => selection T T
local notation "lin" => scalar T T
variable (S : Set design.Candidate)

/-- The linear edge space in a given scope of the reflected network. -/
abbrev Cochains := Freeze.edges design (R := 𝓡) F S

/-- Read all six labels of a native cochain. -/
def labels : Cochains x y S →ₗ[F] (Edge (SingleObj Name) → F) :=
  (arrays T T (fun e : Edge (SingleObj Name) => e.2.1)).toLinearMap.comp
    (Freeze.edges design (R := 𝓡) F S).subtype

/-- The four unconstrained edge entries in travel-independent name order. -/
def read : Cochains x y S →ₗ[F] Quad where
  toFun h := (labels x y S h (loop .e), labels x y S h (loop .a),
    labels x y S h (loop .b), labels x y S h (loop .c))
  map_add' h v := by rw [map_add]; rfl
  map_smul' a h := by rw [map_smul]; rfl

/-- Restore all six labels, including the fixed zero entries. -/
theorem restore (h : Cochains x y S) :
    values (read x y S h).1 (read x y S h).2.1 (read x y S h).2.2.1 (read x y S h).2.2.2 =
      labels x y S h :=
  all_values (labels x y S h) ((row_support T T cells design S h.val).mp h.property).1

/-- All excluded coordinates of the tuple vanish. -/
theorem support (h : Cochains x y S) :
    (b ∉ S → (read x y S h).2.2.1 = 0) ∧ (c ∉ S → (read x y S h).2.2.2 = 0) := by
  have e := ((row_support T T cells design S h.val).mp h.property).2
  exact ⟨e b, e c⟩

/-- The four coordinates already distinguish every cochain in the scope. -/
theorem read_injective : Function.Injective (read x y S) := by
  intro h v e
  apply Subtype.ext
  apply (arrays T T (fun e : Edge (SingleObj Name) => e.2.1)).injective
  change labels x y S h = labels x y S v
  rw [← restore, ← restore x y S v, e]

/-- Every four-tuple with the specified forbidden zeros lifts to a native cochain. -/
theorem read_lift (q : Quad) (hb : b ∉ S → q.2.2.1 = 0) (hc : c ∉ S → q.2.2.2 = 0) :
    ∃ z, read x y S z = q := by
  let g := arrays T T (fun e : Edge (SingleObj Name) => e.2.1)
  let a := values q.1 q.2.1 q.2.2.1 q.2.2.2
  have ok : g.symm a ∈ design.C1 𝓡 S := by
    rw [row_support, show arrays T T (fun e : Edge (SingleObj Name) => e.2.1) = g from rfl,
      g.apply_symm_apply]
    exact ⟨values_fixed _ _ _ _, (forbidden S _ _ _ _).mpr ⟨hb, hc⟩⟩
  let z : Cochains x y S := ⟨g.symm a, ok⟩
  have eq : labels x y S z = a := g.apply_symm_apply a
  refine ⟨z, ?_⟩
  change (labels x y S z (loop .e), labels x y S z (loop .a),
    labels x y S z (loop .b), labels x y S z (loop .c)) = q
  rw [eq]
  rfl

/-- The actual full edge space is a four-dimensional coordinate space. -/
def full : Cochains x y Set.univ ≃ₗ[F] Quad :=
  LinearEquiv.ofBijective (read x y Set.univ)
    ⟨read_injective x y Set.univ, fun q => read_lift x y Set.univ q
      (fun h => (h trivial).elim) (fun h => (h trivial).elim)⟩

/-- The full comparison uses the same four entries as every smaller scope. -/
theorem full_apply (h : Cochains x y Set.univ) : full x y h = read x y Set.univ h := rfl

end SHIGURE.Ariadne.Conservation.Four
