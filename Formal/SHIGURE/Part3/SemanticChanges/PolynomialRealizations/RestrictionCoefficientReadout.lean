import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalSignatureRestriction
import Formal.SHIGURE.Part1.PositiveTranslation
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Typed coordinate readout for actual polynomial reducts

This API supports Proposition 7.9's fixed primitive coefficients. Retyping
keeps every argument position, even for a noninjective sort map. The actual
arity equality then transports the context and the output coordinate.

## Implementation notes

The inverse uses the existing `Var.reindex`; it does not choose an inverse
sort name. Coefficients are extracted from the actual natural reduct and
identified with a variable rename by its value on the generic algebra.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {S T : Signature.{u}}
  {rank : T.SortType → ℕ}

/-- Proposition 7.9(4) coordinate helper. Sort translation leaves the argument index intact,
distinguishing repeated sorts when reading restricted coefficients. -/
theorem position_mapSorts (sorts : S.SortType → T.SortType)
    {Γ : List S.SortType} {s : S.SortType} (i : Var Γ s) :
    (i.mapSorts sorts).position = i.position := by
  induction i with
  | here => rfl
  | there i ih => exact congrArg Nat.succ ih

/-- Retype scalar coordinates by retaining the typed variable position.
The inverse reads positions using `Var.reindex`, so injectivity of sorts is unnecessary. -/
def restrictionInputEquiv (sorts : S.SortType → T.SortType) (rank : T.SortType → ℕ)
    (Γ : List S.SortType) :
    InputCoordinate (rank ∘ sorts) Γ ≃ InputCoordinate rank (Γ.map sorts) where
  toFun p := ⟨⟨sorts p.1.1, p.1.2.mapSorts sorts⟩, p.2⟩
  invFun p := Var.reindex sorts
    (C := fun t => Fin (rank t) → InputCoordinate (rank ∘ sorts) Γ)
    (fun {s} i j => ⟨⟨s, i⟩, j⟩) p.1.2 p.2
  left_inv := by
    rintro ⟨⟨s, i⟩, j⟩
    simp only [Var.reindex_mapSorts]
  right_inv := by
    rintro ⟨⟨t, i⟩, j⟩
    exact Var.forall_mapSorts sorts
      (P := fun {t} i => ∀ j : Fin (rank t),
        (fun p : InputCoordinate (rank ∘ sorts) Γ =>
          (⟨⟨sorts p.1.1, p.1.2.mapSorts sorts⟩, p.2⟩ :
            InputCoordinate rank (Γ.map sorts)))
          (Var.reindex sorts
            (C := fun t => Fin (rank t) → InputCoordinate (rank ∘ sorts) Γ)
            (fun {s} i j => ⟨⟨s, i⟩, j⟩) i j) = ⟨⟨t, i⟩, j⟩)
      (fun i j => congrArg
        (fun p : InputCoordinate (rank ∘ sorts) Γ =>
          (⟨⟨sorts p.1.1, p.1.2.mapSorts sorts⟩, p.2⟩ :
            InputCoordinate rank (Γ.map sorts)))
        (congrFun (Var.reindex_mapSorts sorts
          (C := fun t => Fin (rank t) → InputCoordinate (rank ∘ sorts) Γ)
          (fun {s} i j => ⟨⟨s, i⟩, j⟩) i) j)) i j

/-- Forward readout of the coordinate equivalence uses the actual `Var.mapSorts`. -/
@[simp] theorem restrictionInputEquiv_apply (sorts : S.SortType → T.SortType)
    (Γ : List S.SortType) (s : S.SortType) (i : Var Γ s) (j : Fin (rank (sorts s))) :
    restrictionInputEquiv sorts rank Γ ⟨⟨s, i⟩, j⟩ = ⟨⟨sorts s, i.mapSorts sorts⟩, j⟩ := rfl

/-- Inverse readout recovers the original position and its scalar component. -/
@[simp] theorem restrictionInputEquiv_symm_apply (sorts : S.SortType → T.SortType)
    (Γ : List S.SortType) (s : S.SortType) (i : Var Γ s) (j : Fin (rank (sorts s))) :
    (restrictionInputEquiv sorts rank Γ).symm ⟨⟨sorts s, i.mapSorts sorts⟩, j⟩ =
      ⟨⟨s, i⟩, j⟩ := by
  exact (restrictionInputEquiv sorts rank Γ).symm_apply_apply ⟨⟨s, i⟩, j⟩

/-- The position projection is preserved, including repeated or identified sorts. -/
theorem restrictionInputEquiv_position (sorts : S.SortType → T.SortType)
    (Γ : List S.SortType) (p : InputCoordinate (rank ∘ sorts) Γ) :
    (restrictionInputEquiv sorts rank Γ p).1.2.position = p.1.2.position :=
  position_mapSorts sorts p.1.2

/-- Coordinate functions of actual retyped assignments use the inverse equivalence. -/
theorem assignmentCoordinatesEquiv_mapSorts (sorts : S.SortType → T.SortType)
    (U : Type u) (Γ : List S.SortType)
    (xs : Assignment (fun s => Fin (rank (sorts s)) → U) Γ) :
    assignmentCoordinatesEquiv rank U (Γ.map sorts) (xs.mapSorts sorts) =
      assignmentCoordinatesEquiv (rank ∘ sorts) U Γ xs ∘
        (restrictionInputEquiv sorts rank Γ).symm := by
  funext p
  obtain ⟨⟨⟨s, i⟩, j⟩, rfl⟩ := (restrictionInputEquiv sorts rank Γ).surjective p
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  change (Assignment.mapSorts (X := fun t => Fin (rank t) → U) sorts xs)
    (i.mapSorts sorts) j = xs i j
  rw [Assignment.mapSorts_apply]

/-- Add the actual context equality to the position-preserving coordinate equivalence. -/
def restrictionArityInputEquiv (sorts : S.SortType → T.SortType)
    (rank : T.SortType → ℕ) (Γ : List S.SortType) {Δ : List T.SortType}
    (h : Γ.map sorts = Δ) : InputCoordinate (rank ∘ sorts) Γ ≃ InputCoordinate rank Δ :=
  (restrictionInputEquiv sorts rank Γ).trans (Equiv.cast (congrArg (InputCoordinate rank) h))

/-- Actual assignment transport agrees with coordinate transport along the arity equality. -/
theorem assignmentCoordinatesEquiv_retype (sorts : S.SortType → T.SortType)
    (U : Type u) (Γ : List S.SortType) {Δ : List T.SortType} (h : Γ.map sorts = Δ)
    (xs : Assignment (fun s => Fin (rank (sorts s)) → U) Γ) :
    assignmentCoordinatesEquiv rank U Δ (h ▸ xs.mapSorts sorts) =
      assignmentCoordinatesEquiv (rank ∘ sorts) U Γ xs ∘
        (restrictionArityInputEquiv sorts rank Γ h).symm := by
  cases h
  exact assignmentCoordinatesEquiv_mapSorts sorts U Γ xs

/-- Evaluation of a renamed polynomial reads the actual retyped assignment. -/
theorem aeval_restriction_rename (sorts : S.SortType → T.SortType)
    (U : Type u) [CommRing U] [Algebra R U]
    (Γ : List S.SortType) {Δ : List T.SortType} (h : Γ.map sorts = Δ)
    (xs : Assignment (fun s => Fin (rank (sorts s)) → U) Γ)
    (p : MvPolynomial (InputCoordinate rank Δ) R) :
    aeval (assignmentCoordinatesEquiv (rank ∘ sorts) U Γ xs)
      (rename (restrictionArityInputEquiv sorts rank Γ h).symm p) =
        aeval (assignmentCoordinatesEquiv rank U Δ (h ▸ xs.mapSorts sorts)) p := by
  rw [aeval_rename, assignmentCoordinatesEquiv_retype]

/-- Total primitive input coordinates, including the literal names arity equality. -/
def totalRestrictionInputEquiv (names : SignatureNames S T) (rank : T.SortType → ℕ)
    (f : S.Total) :
    InputCoordinate (rank ∘ names.onSort) (S.totalArity f).inputs ≃
      InputCoordinate rank (T.totalArity (names.onTotal f)).inputs :=
  restrictionArityInputEquiv names.onSort rank _ (congrArg Arity.inputs (names.totalArity f))

/-- Quantity primitive input coordinates, including the literal names arity equality. -/
def quantityRestrictionInputEquiv (names : SignatureNames S T) (rank : T.SortType → ℕ)
    (q : S.Quantity) :
    InputCoordinate (rank ∘ names.onSort) (S.quantityArity q).inputs ≃
      InputCoordinate rank (T.quantityArity (names.onQuantity q)).inputs :=
  restrictionArityInputEquiv names.onSort rank _ (congrArg Arity.inputs (names.quantityArity q))

/-- Abstract arity transport moves the output by `Fin.cast` and the input by the
position equivalence. This API keeps dependent casts away from concrete structures. -/
private theorem arity_readout (sorts : S.SortType → T.SortType)
    (a : Arity S.SortType) (b : Arity T.SortType)
    (h : (⟨a.inputs.map sorts, sorts a.output⟩ : Arity T.SortType) = b)
    (U : Type u) (F : (InputCoordinate rank b.inputs → U) → Fin (rank b.output) → U)
    (x : InputCoordinate (rank ∘ sorts) a.inputs → U)
    (j : Fin (rank (sorts a.output))) :
    cast (congrArg (fun c : Arity T.SortType => Fin (rank c.output) → U) h.symm)
      (F (assignmentCoordinatesEquiv rank U b.inputs
        (congrArg Arity.inputs h ▸
          ((assignmentCoordinatesEquiv (rank ∘ sorts) U a.inputs).symm x).mapSorts sorts))) j =
      F (x ∘ (restrictionArityInputEquiv sorts rank a.inputs
        (congrArg Arity.inputs h)).symm)
        (Fin.cast (congrArg rank (congrArg Arity.output h)) j) := by
  cases h
  rw [assignmentCoordinatesEquiv_mapSorts, Equiv.apply_symm_apply]
  rfl

variable [IsEmpty T.Rel] [IsEmpty T.Partial]

/-- Actual natural total readout after restriction uses the same ordered coordinates. -/
theorem NaturalStructure.restrict_total_app (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (U : Type u) [CommRing U] [Algebra R U]
    (f : S.Total) (x : InputCoordinate (rank ∘ names.onSort) (S.totalArity f).inputs → U)
    (j : Fin (rank (names.onSort (S.totalArity f).output))) :
    ((A.restrict names).total f).app U x ⟨j⟩ =
      (A.total (names.onTotal f)).app U (x ∘ (totalRestrictionInputEquiv names rank f).symm)
        ⟨Fin.cast (congrArg rank (congrArg Arity.output (names.totalArity f))) j⟩ := by
  change (names.restrict (A.toStructure U)).total f
    ((assignmentCoordinatesEquiv (rank ∘ names.onSort) U _).symm x) j = _
  rw [SignatureNames.restrict_total_apply]
  exact arity_readout names.onSort (S.totalArity f) (T.totalArity (names.onTotal f))
    (names.totalArity f) U (fun x j => (A.total (names.onTotal f)).app U x ⟨j⟩) x j

/-- Actual natural quantity readout uses the literal quantity arity equality. -/
theorem NaturalStructure.restrict_quantity_app (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (U : Type u) [CommRing U] [Algebra R U]
    (q : S.Quantity) (x : InputCoordinate (rank ∘ names.onSort) (S.quantityArity q).inputs → U)
    (j : Fin (rank (names.onSort (S.quantityArity q).output))) :
    ((A.restrict names).quantity q).app U x ⟨j⟩ =
      (A.quantity (names.onQuantity q)).app U
        (x ∘ (quantityRestrictionInputEquiv names rank q).symm)
        ⟨Fin.cast (congrArg rank (congrArg Arity.output (names.quantityArity q))) j⟩ := by
  change (names.restrict (A.toStructure U)).quantity q
    ((assignmentCoordinatesEquiv (rank ∘ names.onSort) U _).symm x) j = _
  rw [SignatureNames.restrict_quantity_apply]
  exact arity_readout names.onSort (S.quantityArity q) (T.quantityArity (names.onQuantity q))
    (names.quantityArity q) U (fun x j => (A.quantity (names.onQuantity q)).app U x ⟨j⟩) x j

/-- Explicit coefficient formula for the actual total reduct in Proposition 7.9.
The rename goes from ambient input coordinates back to the selected coordinates. -/
theorem NaturalStructure.coefficients_restrict_total (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (f : S.Total)
    (j : Fin (rank (names.onSort (S.totalArity f).output))) :
    (A.restrict names).coefficients.total f j =
      rename (totalRestrictionInputEquiv names rank f).symm
        (A.coefficients.total (names.onTotal f)
          (Fin.cast (congrArg rank (congrArg Arity.output (names.totalArity f))) j)) := by
  change ((A.restrict names).total f).app _ X ⟨j⟩ = _
  rw [A.restrict_total_app]
  rw [← evaluate_extract_apply]
  rfl

/-- Explicit coefficient formula for the actual quantity reduct in Proposition 7.9. -/
theorem NaturalStructure.coefficients_restrict_quantity (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (q : S.Quantity)
    (j : Fin (rank (names.onSort (S.quantityArity q).output))) :
    (A.restrict names).coefficients.quantity q j =
      rename (quantityRestrictionInputEquiv names rank q).symm
        (A.coefficients.quantity (names.onQuantity q)
          (Fin.cast (congrArg rank (congrArg Arity.output (names.quantityArity q))) j)) := by
  change ((A.restrict names).quantity q).app _ X ⟨j⟩ = _
  rw [A.restrict_quantity_app]
  rw [← evaluate_extract_apply]
  rfl

end SHIGURE.PolynomialRealizations
