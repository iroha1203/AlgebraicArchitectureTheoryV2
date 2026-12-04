import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedPolynomialReducts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearChanges
import Formal.SHIGURE.Part1.FixedModels

/-! # The independent fixed data of a moving polynomial comparison

The common closed signature is included at both endpoints. It retains all
primitive input and output sorts. The specified ranks and sort correspondence
give the transported identity components of H; no finished preservation or
fixed-reduct certificate is part of these inputs.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  {K : Signature.{u}} {ρ : K.SortType → ℕ} {i : Interpretation T₀ T₁}

/-- Definition 2.2's common closed fixed data, independently of varying endpoints. -/
structure MovingFixedData (R : Type u) [CommRing R]
    {T₀ T₁ : Theory.{u}} (i : Interpretation T₀ T₁)
    (m : T₀.signature.SortType → ℕ) (n : T₁.signature.SortType → ℕ)
    (K : Signature.{u}) (ρ : K.SortType → ℕ) where
  sourceNames : Subsignature K T₀.signature
  targetNames : Subsignature K T₁.signature
  data : NaturalStructure R K ρ
  sourceRanks : ∀ s, m (sourceNames.val.onSort s) = ρ s
  targetRanks : ∀ s, n (targetNames.val.onSort s) = ρ s
  sharedSorts : ∀ s, i.onSort (sourceNames.val.onSort s) = targetNames.val.onSort s

namespace MovingFixedData

/-- Fixed-data inputs are determined by their two closed inclusions and primitive values. -/
@[ext] theorem ext {D E : MovingFixedData R i m n K ρ}
    (source : D.sourceNames = E.sourceNames) (target : D.targetNames = E.targetNames)
    (values : D.data = E.data) : D = E := by
  cases D
  cases E
  cases source
  cases target
  cases values
  rfl

/-- A closed fixed vocabulary has no relations when its ambient polynomial vocabulary has none. -/
def relIsEmpty [IsEmpty T₀.signature.Rel] (D : MovingFixedData R i m n K ρ) : IsEmpty K.Rel :=
  ⟨fun r => isEmptyElim (D.sourceNames.val.onRel r)⟩

/-- The same actual inclusion excludes partial primitives from the fixed vocabulary. -/
def partialIsEmpty [IsEmpty T₀.signature.Partial]
    (D : MovingFixedData R i m n K ρ) : IsEmpty K.Partial :=
  ⟨fun p => isEmptyElim (D.sourceNames.val.onPartial p)⟩

/-- The fixed source sorts come from the actual closed inclusion. -/
def fixedSorts (D : MovingFixedData R i m n K ρ) : Set T₀.signature.SortType :=
  Set.range D.sourceNames.val.onSort

/-- The exact fixed H rank equality follows from the two prescribed rank identifications. -/
theorem fixedRanks (D : MovingFixedData R i m n K ρ) :
    ∀ s ∈ D.fixedSorts, n (i.onSort s) = m s := by
  rintro _ ⟨s, rfl⟩
  rw [D.sharedSorts s]
  exact (D.targetRanks s).trans (D.sourceRanks s).symm

/-- Every coefficient map changes only the independent fixed primitive values. -/
def baseChange {R' : Type u} [CommRing R'] (D : MovingFixedData R i m n K ρ)
    (f : R →+* R') : MovingFixedData R' i m n K ρ where
  sourceNames := D.sourceNames
  targetNames := D.targetNames
  data := D.data.baseChange f
  sourceRanks := D.sourceRanks
  targetRanks := D.targetRanks
  sharedSorts := D.sharedSorts

/-- The closed selected vocabulary, and hence its fixed sorts, is unchanged by coefficients. -/
@[simp] theorem baseChange_fixedSorts {R' : Type u} [CommRing R']
    (D : MovingFixedData R i m n K ρ) (f : R →+* R') :
    (D.baseChange f).fixedSorts = D.fixedSorts := rfl

/-- Fixed primitive values are transported by the original independent semantic operation. -/
@[simp] theorem baseChange_data {R' : Type u} [CommRing R']
    (D : MovingFixedData R i m n K ρ) (f : R →+* R') :
    (D.baseChange f).data = D.data.baseChange f := rfl

end MovingFixedData

end SHIGURE.PolynomialRealizations
