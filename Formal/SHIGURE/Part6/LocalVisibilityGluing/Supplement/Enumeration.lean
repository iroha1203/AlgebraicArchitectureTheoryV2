import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Failures
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Family
import Mathlib.Data.Fintype.Basic

/-! # Effective enumeration of the two initial failure tables

Theorem 20.25, construction underlying (20.9).

## Implementation notes

For each patch we test every pair before filtering by the Law. We
then form the product of the filtered tables and test each tuple for
a false match. Both lists contain genuine counterexamples, and every
such counterexample is accounted for even if input labels repeat.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))
variable (T : Table X)

section Pairs

variable [∀ i, DecidableEq (Z i)] [∀ i, DecidableEq (M.initial.localValue i)]

/-- A local failure requires only tests on evaluated and public values. -/
instance decidablePairFails (i : I) (p : X i × X i) :
    Decidable (M.pairFails e i p) := by
  unfold pairFails
  infer_instance

/-- All local failures on all original candidate pairs. -/
def badPairs : List (M.BadPair e) :=
  T.patches.flatMap fun i =>
    (certify ((T.rows i).product (T.rows i)) (M.pairFails e i)).map (Sigma.mk i)

/-- Every local failure occurs in the pair enumeration. -/
theorem mem_badPairs (p : M.BadPair e) : p ∈ M.badPairs e T := by
  obtain ⟨i, p⟩ := p
  apply List.mem_flatMap.mpr
  refine ⟨i, T.cover i, List.mem_map.mpr ⟨p, ?_, rfl⟩⟩
  rw [mem_certify]
  exact List.mem_product.mpr ⟨T.complete i p.val.1, T.complete i p.val.2⟩

end Pairs

section Families

variable [Fintype E] [∀ d, DecidableEq (W d)] [∀ d, DecidableEq (M.initial.sharedValue d)]

/-- Evaluate both overlap comparisons on the actual tuple. -/
instance decidableFamilyFails (x : ∀ i, lawful e ok i) :
    Decidable (M.familyFails e ok x) :=
  decidable_of_iff _ (and_congr (S.mem_published (lawful e ok) M.initial.u x)
    (not_congr (S.mem_actual (lawful e ok) x))).symm

variable [DecidableEq I] [∀ i, DecidablePred (· ∈ ok i)]

/-- All initial false matches in the tuple table. -/
def badFamilies : List (M.BadFamily e ok) :=
  certify (T.families e ok) (M.familyFails e ok)

/-- Every false match of local solutions appears in this enumeration. -/
theorem mem_badFamilies (x : M.BadFamily e ok) : x ∈ M.badFamilies e ok T :=
  (mem_certify _ _ x).mpr (T.mem_families e ok x.val)

end Families

variable [∀ i, DecidableEq (Z i)] [∀ i, DecidableEq (M.initial.localValue i)]
variable [Fintype E] [∀ d, DecidableEq (W d)] [∀ d, DecidableEq (M.initial.sharedValue d)]
variable [DecidableEq I] [∀ i, DecidablePred (· ∈ ok i)]

/-- Theorem 20.25. Enumerate initial failures, retaining the full witnesses. -/
def failures : List (M.Failure e ok) :=
  (M.badPairs e T).map Sum.inl ++ (M.badFamilies e ok T).map Sum.inr

/-- Exhaustion of both kinds of failure by the computed list. -/
theorem mem_failures (b : M.Failure e ok) : b ∈ M.failures e ok T := by
  cases b with
  | inl p => exact List.mem_append_left _ (List.mem_map_of_mem (M.mem_badPairs e T p))
  | inr x => exact List.mem_append_right _ (List.mem_map_of_mem (M.mem_badFamilies e ok T x))

end SHIGURE.LocalVisibility.Supplement.Menu
