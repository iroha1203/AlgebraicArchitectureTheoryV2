import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTableRank
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelShiftExamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelUniqueness

/-!
# Independence tests for the three conditions in Theorem 23.10

The two-port diagonal table has the prescribed rank even when it
fails both shift tests. On a single line with identity input and
observation, the identity loop instead passes the first two tests
and fails the written Law requiring the operation to vanish.

## Implementation notes

Evaluation on the empty axes detects the correct rank in the first
example. In the second we test the reconstructed sheaf map using its
one-letter public value. The negative statements hold over each
nonzero commutative ring in the indicated universe.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

namespace DiagonalHankel

open RankOneHankel

/-- Both proposed projectors give the same actual rank-one minor ideals
for the unshifted map. -/
theorem table_minors (X : Scheme.{0}) (i j : Fin 2) :
    (table X i j).Minors (fun _ => 1) := by
  intro s
  rw [unshifted]
  letI : Epi (inputMap X s i) := epi_of_epi_fac (inputMap_split X s i)
  have h := congrArg dualMap (outputMap_split X s i)
  rw [dualMap_comp, dualMap_id] at h
  letI : Epi (dualMap (outputMap X s i)) := epi_of_epi_fac h
  exact HankelChart.minorCondition_of_factors _ _ _ _ (Examples.freeModule_hasRank X 1)

/-- The two-input, two-output example satisfies Condition 1 but fails
Condition 2, with the original nonzero-ring quantifier. -/
theorem complementary_independence (R : CommRingCat.{0}) [Nontrivial R] :
    (table (Spec R) 0 1).Minors (fun _ => 1) ∧ ¬ (table (Spec R) 0 1).Shifts :=
  ⟨table_minors (Spec R) 0 1, complementary_not_shifts R⟩

/-- Changing the prescribed rank to zero fails Condition 1, even for the
positive shift example. -/
theorem wrong_rank (R : CommRingCat.{0}) [Nontrivial R] :
    ¬ (table (Spec R) 0 0).Minors (fun _ => 0) := by
  intro hm
  have h := ((table (Spec R) 0 0).minorCondition_zero ()).mp (hm ())
  rw [unshifted] at h
  letI : Epi (inputMap (Spec R) () 0) := epi_of_epi_fac (inputMap_split (Spec R) () 0)
  have hz := zero_of_epi_comp (inputMap (Spec R) () 0) h
  apply line_nonzero R
  rw [← outputMap_split (Spec R) () 0, hz, zero_comp]

end DiagonalHankel

namespace RankOneHankel

/-- The primitive Law used to distinguish the final test from the first two. -/
def zeroLoopLaw (k : Type) : LinearLawPresentation k Loop where
  Index := Unit
  law _ := ⟨.state (), .state (), .operation (), .zero⟩

/-- A one-input, one-output proposal whose empty and one-letter entries
are both the identity. -/
def identityTable (X : Scheme.{0}) : HankelTable X Loop (fun _ => 1) (fun _ => 1) 0 :=
  publicTable (system X (𝟙 _)) 0

/-- Both named entries have value one, including the shifted entry. -/
theorem identityTable_entries (X : Scheme.{0}) :
    (identityTable X).entry (.nil ()) (Nat.zero_le _) = 𝟙 _ ∧
      (identityTable X).entry (.snoc (u := ()) (.nil ()) ()) (le_refl 1) = 𝟙 _ := by
  simp only [identityTable, publicTable_entry, publicWord, evaluate_nil, evaluate_snoc,
    system, Category.id_comp, and_self]

/-- The actual unshifted Hankel map satisfies Condition 1 on every test scheme. -/
theorem identityTable_minors (X : Scheme.{0}) : (identityTable X).Minors (fun _ => 1) := by
  have hpos : 0 < ∑ _ : Unit, (1 : ℕ) := by simp
  have hb : wordBound (fun _ : Unit => 1) = 0 := by simp [wordBound]
  have hm := publicTable_minors (system X (𝟙 _)) (fun _ => Examples.freeModule_hasRank X 1)
    (isMinimal X _) hpos
  rw [hb] at hm
  exact hm

/-- The one-letter entry acts as the empty entry. -/
theorem identityTable_shifted (X : Scheme.{0}) (e : Loop () ()) :
    (identityTable X).shiftedHankelMap (s := ()) (t := ()) e =
      (identityTable X).hankelMap () := by
  rw [identityTable, publicTable_shiftedHankelMap, publicTable_hankelMap,
    shiftedHankelMap, hankelMap]
  exact congrArg (fun z => boundedWordReachMap (system X (𝟙 _)) () 0 ≫ z)
    (Category.id_comp _)

/-- The shifted map equals the unshifted map, so the two shift conditions hold. -/
theorem identityTable_shifts (X : Scheme.{0}) : (identityTable X).Shifts := by
  constructor
  · intro s t e
    cases s
    cases t
    rw [identityTable_shifted, kernel.condition]
  · intro s t e
    cases s
    cases t
    rw [identityTable_shifted]
    exact ⟨𝟙 _, Category.id_comp _⟩

/-- The same table passes Condition 3 for the idempotence Law. The induced
operation is the identity by uniqueness on the image. -/
theorem identityTable_projector :
    let X := Examples.integerScheme
    SatisfiesLinearLaws projector (𝟙 X)
      ((identityTable X).reconstruct (identityTable_shifts X)) := by
  let X := Examples.integerScheme
  let h := identityTable_shifts X
  have ht : 𝟙 _ = h.operation (s := ()) (t := ()) () := by
    apply h.operation_unique
    rw [Category.id_comp, HankelTable.projection_inclusion, identityTable_shifted]
  apply (satisfiesLinearLaws_iff_sheaf _ _ _).mpr
  intro i
  change h.operation (s := ()) (t := ()) () ≫ h.operation (s := ()) (t := ()) () =
    h.operation (s := ()) (t := ()) ()
  rw [← ht, Category.id_comp]

/-- A one-letter identity rules out the written Law for the actual reconstructed
system. No field or reduction of the coefficient ring is needed. -/
theorem identityTable_not_zeroLaw (R : CommRingCat.{0}) [Nontrivial R] :
    ¬ SatisfiesLinearLaws (zeroLoopLaw R) (𝟙 (Spec R))
      ((identityTable (Spec R)).reconstruct (identityTable_shifts (Spec R))) := by
  let a := identityTable (Spec R)
  let h := identityTable_shifts (Spec R)
  intro hlaw
  have hz : (a.reconstruct h).operation (s := ()) (t := ()) () = 0 :=
    (satisfiesLinearLaws_iff_sheaf (zeroLoopLaw R) (𝟙 (Spec R)) _).mp hlaw ()
  apply line_nonzero R
  have he := (identityTable_entries (Spec R)).2
  change a.entry (.snoc (u := ()) (.nil ()) ()) (le_refl 1) = _ at he
  rw [← a.publicTable_reconstruct h, publicTable_entry, publicWord,
    evaluate_snoc, hz, comp_zero, zero_comp, comp_zero] at he
  exact he.symm

/-- Theorem 23.10, independence of Condition 3. -/
theorem identityTable_independence (R : CommRingCat.{0}) [Nontrivial R] :
    let a := identityTable (Spec R)
    a.Minors (fun _ => 1) ∧ a.Shifts ∧
      ¬ SatisfiesLinearLaws (zeroLoopLaw R) (𝟙 (Spec R))
        (a.reconstruct (identityTable_shifts (Spec R))) :=
  ⟨identityTable_minors (Spec R), identityTable_shifts (Spec R), identityTable_not_zeroLaw R⟩

end RankOneHankel

end

end SHIGURE.MinimalScheme
