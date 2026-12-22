import Formal.SHIGURE.Part7.LocalReconstruction.SheafAdmissibilityExamples

/-! # Separating the affine test conditions (Theorem 22.2a)

## Implementation notes

The principal opens of 1 and -1 in the integer ring meet on the entire
spectrum. Opposite Boolean answers there cannot agree. A second test,
on the zero ring, separates agreement from the existence of a global
section and also distinguishes forward transport from local membership.
-/

namespace SHIGURE.Reconstruction.AffineTests.Examples

open CategoryTheory Opposite SheafTables

noncomputable section

/-- Two different units defining the same principal open. -/
def units : Finset (ring intTest) := ({1, -1} : Finset ℤ)

/-- A presheaf with two different possible outputs on the overlap. -/
abbrev twoSections : (Site (CommRingCat.of ℤ))ᵒᵖ ⥤ Type 0 :=
  (CategoryTheory.Functor.const _).obj Bool

/-- Assign true to the chart for 1 and false to the other chart. -/
def signChoice (a : ℤ) : Bool := decide (a = 1)

/-- The restrictions to the product localization separate equal and unequal assignments. -/
theorem agreement_pair :
    Agrees twoSections intTest units (fun _ => true) ∧
    ¬ Agrees twoSections intTest units (fun i => signChoice i.val) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro h
  have h₁ : (1 : ℤ) ∈ ({1, -1} : Finset ℤ) := by simp
  have h₂ : (-1 : ℤ) ∈ ({1, -1} : Finset ℤ) := by simp
  have e := h ⟨1, h₁⟩ ⟨-1, h₂⟩
  exact (by decide : signChoice 1 ≠ signChoice (-1)) e

/-- The empty family has a matching assignment, but the empty carrier has no root section. -/
theorem equalizer_pair :
    Equalizer ((CategoryTheory.Functor.const _).obj Unit) zeroTest ∅ ∧
      ¬ Equalizer ((CategoryTheory.Functor.const _).obj Empty) zeroTest ∅ := by
  refine ⟨singleton_matches zeroTest ∅ span_zero, ?_⟩
  intro h
  obtain ⟨x, _⟩ := h (fun i => False.elim (Finset.notMem_empty _ i.property))
    (fun i => False.elim (Finset.notMem_empty _ i.property))
  exact Empty.elim x

/-- On the actual affine topology the unrestricted sieve test also rejects this carrier. -/
theorem affine_matching_pair :
    Matching (topology (CommRingCat.of PUnit.{1})) ((CategoryTheory.Functor.const _).obj Unit) ∧
      ¬ Matching (topology (CommRingCat.of PUnit.{1})) ((CategoryTheory.Functor.const _).obj Empty) :=
  ⟨(matching_principal_iff _).mpr singleton_matches,
    fun h => empty_rejected ((matching_principal_iff _).mp h)⟩

/-- A principal matching certificate can be given on the singleton but on no
carrier with an empty set of sections at the zero test. -/
theorem carrier_pair :
    (∃ a : AlgebraCarrier (CommRingCat.of PUnit.{1}), a.1 (op zeroTest) = Unit) ∧
      ¬ ∃ a : AlgebraCarrier (CommRingCat.of PUnit.{1}), a.1 (op zeroTest) = Empty := by
  refine ⟨⟨(carrierEquiv _).symm (Carrier.read singleton), rfl⟩, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨x, _⟩ := a.2.property zeroTest ∅ span_zero
    (fun i => False.elim (Finset.notMem_empty _ i.property))
    (fun i => False.elim (Finset.notMem_empty _ i.property))
  exact Empty.elim (cast ha x)

/-- The two constant answers both commute with transport, but locality forces the
positive one. This holds for both presentations of the membership test. -/
theorem local_membership_pair :
    (LocalMembership (F := singleton) (answers True) ∧
      ¬ LocalMembership (F := singleton) (answers False)) ∧
    (PrincipalMembership (F := singleton) (answers True) ∧
      ¬ PrincipalMembership (F := singleton) (answers False)) :=
  ⟨⟨(answers_iff True).2.mpr trivial, (answers_iff False).2.mp⟩, membership_pair⟩

end

end SHIGURE.Reconstruction.AffineTests.Examples
