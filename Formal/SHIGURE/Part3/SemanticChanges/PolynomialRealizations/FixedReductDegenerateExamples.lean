import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalRestrictionBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.DegenerateModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RestrictionCoefficientReadout

/-! # Fixed reducts over the zero ring and in rank zero

A noninjective coefficient map may remove a fixed-data mismatch. Rank-zero
carriers satisfy the same all-coefficient and actual-reduct criteria without
requiring nonempty coordinates. The actual source model retains its Law.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedReductDegenerateExamples

open ActualModelExamples NaturalRestrictionBasicExamples DegenerateModelExamples

/-- Scalar reduction of the original independent nonlinear model. -/
def zeroRingSource : NaturalModel (ZMod 1) theory (fun _ => 1) :=
  model.baseChange (algebraMap ℤ (ZMod 1))

/-- The independently specified constant-one fixed data reduces to the zero coefficient ring. -/
def zeroRingFixedData : NaturalStructure (ZMod 1) parameterSignature (fun _ => 1) :=
  (fixedNatural 1).baseChange (algebraMap ℤ (ZMod 1))

/-- The previously nonzero coefficient vanishes after scalar reduction, so fixedness is not reflected. -/
theorem zeroRing_fixed_one :
    FixedPolynomialReduct parameterNames.val fixedRanks zeroRingSource.val zeroRingFixedData :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun q => nomatch q⟩

/-- This coefficient fact reaches the original fixed-data category on every zero-ring algebra. -/
def zeroRingFixedModel (U : Type) [CommRing U] [Algebra (ZMod 1) U] :
    FixedModel theory parameterNames (zeroRingFixedData.toStructure U) :=
  ⟨zeroRingSource.evaluate U,
    (fixedPolynomialReduct_iff_actual_reduct parameterNames.val fixedRanks zeroRingSource.val
      zeroRingFixedData).1 zeroRing_fixed_one U⟩

/-- The zero-ring fixed object retains the independently base-changed original model. -/
theorem zeroRingFixedModel_model (U : Type) [CommRing U] [Algebra (ZMod 1) U] :
    (zeroRingFixedModel U).model = zeroRingSource.evaluate U := rfl

/-- Every ambient carrier has rank zero, with all original primitive names retained. -/
def rankZeroNatural (R : Type) [CommRing R] : NaturalStructure R signature (fun _ => 0) :=
  zeroRankNatural R signature

/-- The independent fixed signature has the same empty output coordinates. -/
def rankZeroData (R : Type) [CommRing R] : NaturalStructure R parameterSignature (fun _ => 0) :=
  zeroRankNatural R parameterSignature

/-- The prescribed ambient and fixed ranks agree exactly in rank zero. -/
def zeroRanks : ∀ s : parameterSignature.SortType,
    (fun _ : SortName => 0) (parameterNames.val.onSort s) =
      (fun _ : parameterSignature.SortType => 0) s := fun _ => rfl

/-- The same fixed-coefficient predicate permits zero ranks over every commutative ring. -/
theorem rankZero_fixed (R : Type) [CommRing R] :
    FixedPolynomialReduct parameterNames.val zeroRanks (rankZeroNatural R) (rankZeroData R) :=
  ⟨fun _ j => Fin.elim0 j, fun q => nomatch q⟩

/-- The original written Law still holds in the actual zero-rank model. -/
def rankZeroModel (R : Type) [CommRing R] : NaturalModel R theory (fun _ => 0) :=
  ⟨rankZeroNatural R, fun _ _ _ => by
    intro name
    apply (Law.holds_equality_totalValue_iff quantityTerm mixAtZero _).2
    intro xs
    funext j
    exact Fin.elim0 j⟩

/-- The all-algebra fixed criterion constructs actual fixed objects in rank zero as well. -/
def rankZeroFixedModel (R U : Type) [CommRing R] [CommRing U] [Algebra R U] :
    FixedModel theory parameterNames ((rankZeroData R).toStructure U) :=
  ⟨(rankZeroModel R).evaluate U,
    (fixedPolynomialReduct_iff_actual_reduct parameterNames.val zeroRanks (rankZeroNatural R)
      (rankZeroData R)).1 (rankZero_fixed R) U⟩

/-- Fixedness does not alter the underlying zero-rank actual model. -/
theorem rankZeroFixedModel_model (R U : Type) [CommRing R] [CommRing U] [Algebra R U] :
    (rankZeroFixedModel R U).model = (rankZeroModel R).evaluate U := rfl

/-- Identifying sort names retains the two positions of a repeated input. -/
def repeatedInputEquiv :
    InputCoordinate (sig := signature) (fun _ => 1) [.state, .state] ≃
      InputCoordinate (sig := parameterSignature) (fun _ => 1) [(), ()] :=
  restrictionInputEquiv (S := signature) (T := parameterSignature)
    (fun _ => ()) (fun _ => 1) [.state, .state]

/-- The first repeated argument is still the first scalar input. -/
theorem repeated_first_position :
    (repeatedInputEquiv ⟨⟨.state, .here⟩, 0⟩).1.2.position = 0 := rfl

/-- The second repeated argument stays distinct after identifying every sort. -/
theorem repeated_second_position :
    (repeatedInputEquiv ⟨⟨.state, .there .here⟩, 0⟩).1.2.position = 1 := rfl

/-- A noninjective sort map does not collapse the coordinates of repeated inputs. -/
theorem repeated_inputs_distinct :
    repeatedInputEquiv ⟨⟨.state, .here⟩, 0⟩ ≠
      repeatedInputEquiv ⟨⟨.state, .there .here⟩, 0⟩ := by
  intro same
  have positions := congrArg (fun p => p.1.2.position) same
  exact (by decide : (0 : ℕ) ≠ 1) positions

end SHIGURE.PolynomialRealizations.FixedReductDegenerateExamples
