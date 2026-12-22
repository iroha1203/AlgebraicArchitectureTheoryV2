import Formal.SHIGURE.Part7.LocalReconstruction.AffineCopying
import Mathlib.Algebra.Ring.PUnit

/-! # Admissibility of algebra test tables (Theorem 22.2a)

## Implementation notes

The zero ring has the empty finite principal cover. Its matching test
requires one section, and membership must hold on that section. Testing
only transport equations would also allow an empty carrier or an empty
membership table. On the integer ring the empty sieve fails to cover,
which distinguishes families of tests that fail the coverage requirements.
The last example tests both copying conditions on the same finite tables
over the product of two copies of the integer ring.
-/

namespace SHIGURE.Reconstruction.AffineTests.Examples

open CategoryTheory Opposite SheafTables AlgebraicGeometry

noncomputable section

/-- A test algebra over the zero coefficient ring. -/
abbrev zeroTest : Site (CommRingCat.of PUnit.{1}) := op (Under.mk (𝟙 _))

/-- The identity test of the integers. -/
abbrev intTest : Site (CommRingCat.of ℤ) := op (Under.mk (𝟙 _))

/-- The empty set of elements generates the unit ideal at the zero test. -/
theorem span_zero : Ideal.span (↑(∅ : Finset (ring zeroTest)) : Set (ring zeroTest)) = ⊤ := by
  apply top_unique
  intro x _
  rw [show x = 0 from @Subsingleton.elim PUnit.{1} _ _ _]
  exact Ideal.zero_mem _

/-- The zero test admits the empty principal cover. -/
theorem zero_cover : (⊥ : Sieve zeroTest) ∈ topology _ zeroTest :=
  cover_of_span _ _ ∅ span_zero (fun i => False.elim (Finset.notMem_empty _ i.property))

/-- The same empty sieve does not cover the integer test. -/
theorem integer_not_cover : (⊥ : Sieve intTest) ∉ topology _ intTest := by
  intro h
  obtain ⟨s, hs, hS⟩ := (principal_basis _ _).mp h
  have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => hS ⟨i, hi⟩
  rw [he, Finset.coe_empty, Ideal.span_empty] at hs
  exact (bot_ne_top : (⊥ : Ideal ℤ) ≠ ⊤) hs

/-- The singleton carrier satisfies all the finite equalizers. -/
theorem singleton_matches :
    PrincipalMatching ((CategoryTheory.Functor.const (Site (CommRingCat.of PUnit.{1}))ᵒᵖ).obj Unit) := by
  intro U s hs x hx
  exact ⟨(), fun _ => @Subsingleton.elim Unit _ _ _, fun _ _ => @Subsingleton.elim Unit _ _ _⟩

/-- The empty carrier satisfies both transport equations and still fails
the equalizer on the empty family. -/
theorem empty_rejected :
    ¬ PrincipalMatching ((CategoryTheory.Functor.const (Site (CommRingCat.of PUnit.{1}))ᵒᵖ).obj Empty) := by
  intro h
  obtain ⟨x, _⟩ := h zeroTest ∅ span_zero
    (fun i => False.elim (Finset.notMem_empty _ i.property))
    (fun i => False.elim (Finset.notMem_empty _ i.property))
  exact Empty.elim x

/-- The genuine sheaf assembled from the one-section test presheaf. -/
def singleton : Sheaf (topology (CommRingCat.of PUnit.{1})) (Type 0) :=
  ⟨_, (principal_iff _).mp singleton_matches⟩

/-- Constant membership answers on every finite part of the singleton graph. -/
def answers (b : Prop) : MembershipTable singleton := Tables.read fun _ => b

/-- Both the principal and general tests force membership at the empty cover.
Both choices satisfy forward transport. -/
theorem answers_iff (b : Prop) :
    (PrincipalMembership (F := singleton) (answers b) ↔ b) ∧
      (LocalMembership (F := singleton) (answers b) ↔ b) := by
  have h : PrincipalMembership (F := singleton) (answers b) ↔ b :=
    ⟨fun t => t.2 zeroTest ∅ span_zero () (fun i => False.elim (Finset.notMem_empty _ i.property)),
      fun hb => ⟨fun _ _ _ _ _ => hb, fun _ _ _ _ _ => hb⟩⟩
  exact ⟨h, (principalMembership_iff (F := singleton) (answers b)).symm.trans h⟩

/-- Positive and negative membership tests on the same carrier and site. -/
theorem membership_pair :
    PrincipalMembership (F := singleton) (answers True) ∧
      ¬ PrincipalMembership (F := singleton) (answers False) :=
  ⟨(answers_iff True).1.mpr trivial, (answers_iff False).1.mp⟩

/-- The actual affine charts give small covers of all relative schemes. -/
theorem affine_covers : DenseTests.SmallCovers (spectrum (CommRingCat.of ℤ))
    (Scheme.zariskiTopology.over (Spec (CommRingCat.of ℤ))) :=
  small_cover _

/-- Removing every test leaves the integer algebra uncovered. -/
theorem no_tests :
    let P : ObjectProperty (Site (CommRingCat.of ℤ)) := fun _ => False
    ¬ DenseTests.SmallCovers P.ι (topology (CommRingCat.of ℤ)) := by
  intro P h
  obtain ⟨I, A, f, hf⟩ := h intTest
  apply integer_not_cover
  refine (topology _).superset_covering ?_ hf
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact False.elim (A i).property

/-- The actual affine spectrum detects the topology. A constant test at
the zero ring would incorrectly allow the empty cover over the integers. -/
theorem cover_pair :
    DenseTests.DetectsCovers (spectrum (CommRingCat.of ℤ)) (topology _)
      (Scheme.zariskiTopology.over (Spec (CommRingCat.of ℤ))) ∧
    ¬ DenseTests.DetectsCovers ((CategoryTheory.Functor.const (Site (CommRingCat.of ℤ))).obj zeroTest)
      (topology _) (topology _) := by
  refine ⟨DenseTests.cover_iff _ _ _, ?_⟩
  intro e
  exact integer_not_cover ((e (V := intTest) (S := ⊥) (T := ⊥) (fun _ _ => Iff.rfl)).mpr zero_cover)

open SHIGURE.Copying in
/-- On the very same algebra data, both forms of the copying test accept
the local disjunction and reject its replacement by the first atom alone. -/
theorem copying_pair :
    let R := CommRingCat.of (ℤ × ℤ)
    let T : Theory := ⟨twoValueSignature, PUnit, fun _ => twoValueLaw⟩
    let B : Theory := ⟨twoValueSignature, PUnit,
      fun _ => ⟨[PUnit.unit], .truth, equalDesignated false⟩⟩
    let M := constantStructure (productSpectrum ℤ) twoValueStructure
    let A := (reconstruction R _).functor.obj M
    copying R T A ∧ ¬ copying R B A ∧
      testConditions R T A.assemble ∧ ¬ testConditions R B A.assemble := by
  intro R T B M A
  let N := (constantCopyingModelFunctor T (ℤ × ℤ)).obj
    ⟨twoValueStructure, fun _ => twoValueLaw_native⟩
  have yes : copying R T A := ((copyingEquivalence R T).functor.obj N).property
  have no : ¬ copying R B A := by
    intro h
    obtain ⟨x, _, hx⟩ := product_disjunction ℤ
    exact hx false (h.2 PUnit.unit _ x trivial)
  exact ⟨yes, no, (copying_iff R T A).mp yes, fun h => no ((copying_iff R B A).mpr h)⟩

end

end SHIGURE.Reconstruction.AffineTests.Examples
