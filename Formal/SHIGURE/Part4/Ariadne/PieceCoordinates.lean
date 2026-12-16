import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Set.Basic

/-! # Restriction of cochain coordinates in Construction 11.2

## Implementation notes

Use the product over the original names that belong to the piece.
Zero extension splits the restriction as a homomorphism of graded
groups. We do not ask this splitting to commute with the differentials.
-/

noncomputable section
namespace SHIGURE.Ariadne.Piece
universe u v w t
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)] {U W Z : Set I}

/-- The product of the selected groups, including the empty product. -/
abbrev Values (A : I → Type v) (U : Set I) := ∀ i : U, A i.val

/-- Drop coordinates outside the subset of names. -/
def cut (U : Set I) : (∀ i, A i) →+ Values A U where
  toFun d i := d i.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Extend a partial cochain by zero on the other names. -/
def extend (U : Set I) : Values A U →+ (∀ i, A i) := by
  classical
  exact {
    toFun d i := if h : i ∈ U then d ⟨i, h⟩ else 0
    map_zero' := by funext i; split <;> rfl
    map_add' := by intro d e; funext i; simp only [Pi.add_apply]; split <;> simp
  }

/-- Evaluation of restriction at a retained coordinate. -/
theorem cut_apply (d : ∀ i, A i) (i : U) : cut A U d i = d i.val := rfl

/-- Extension is unchanged on the piece. -/
theorem extend_mem (d : Values A U) {i : I} (h : i ∈ U) :
    extend A U d i = d ⟨i, h⟩ := dif_pos h

/-- Extension vanishes off the piece. -/
theorem extend_out (d : Values A U) {i : I} (h : i ∉ U) : extend A U d i = 0 := dif_neg h

/-- Restriction after extension is the identity in every degree. -/
theorem cut_extend (d : Values A U) : cut A U (extend A U d) = d :=
  funext fun i => extend_mem A d i.property

/-- Restriction of the product is surjective, also for infinite index sets. -/
theorem cut_surjective (U : Set I) : Function.Surjective (cut A U) :=
  fun d => ⟨_, cut_extend A d⟩

/-- Restriction between nested pieces. -/
def res (h : U ⊆ W) : Values A W →+ Values A U where
  toFun d i := d ⟨i.val, h i.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The identity inclusion preserves the cochain. -/
theorem res_refl (d : Values A U) : res A (Set.Subset.refl U) d = d := rfl

/-- Restriction through an intermediate piece is direct restriction. -/
theorem res_trans (h : U ⊆ W) (k : W ⊆ Z) (d : Values A Z) :
    res A h (res A k d) = res A (h.trans k) d := rfl

/-- Global and local restrictions commute. -/
theorem res_cut (h : U ⊆ W) (d : ∀ i, A i) : res A h (cut A W d) = cut A U d := rfl

/-- Every local cochain extends to each larger piece as a cochain. -/
theorem res_surjective (h : U ⊆ W) : Function.Surjective (res A h) :=
  fun d => ⟨cut A W (extend A U d), cut_extend A d⟩

end SHIGURE.Ariadne.Piece
