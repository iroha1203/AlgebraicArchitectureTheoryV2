import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMaps
import Formal.SHIGURE.Part1.Models

/-! # Arbitrary polynomial primitive operations on finite free carriers

The semantic input is a natural family on every coefficient algebra for each
primitive total operation and quantity. Polynomial coefficients are extracted
at the generic input, rather than being fields of the semantic structure.
Relations and partial operations are excluded only when evaluating in the
Part I structure category, as in the realization scheme of Chapter 7.5.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {sig : Signature.{u}} (rank : sig.SortType → ℕ)

/-- A scalar coordinate at a typed argument position, including repeated sorts. -/
abbrev InputCoordinate (Γ : List sig.SortType) :=
  Σ p : (Σ s, Var Γ s), Fin (rank p.1)

/-- Typed assignments and all scalar input coordinates contain the same data. -/
def assignmentCoordinatesEquiv (S : Type u) (Γ : List sig.SortType) :
    Assignment (fun s => Fin (rank s) → S) Γ ≃ (InputCoordinate rank Γ → S) where
  toFun xs p := xs p.1.2 p.2
  invFun f := ⟨fun {s} i j => f ⟨⟨s, i⟩, j⟩⟩
  left_inv xs := by
    apply Assignment.ext
    intro s i
    rfl
  right_inv f := by
    funext ⟨⟨s, i⟩, j⟩
    rfl

/-- Coordinate readout returns the original typed component. -/
@[simp] theorem assignmentCoordinatesEquiv_apply (S : Type u)
    {Γ : List sig.SortType} (xs : Assignment (fun s => Fin (rank s) → S) Γ)
    (s : sig.SortType) (i : Var Γ s) (j : Fin (rank s)) :
    assignmentCoordinatesEquiv rank S Γ xs ⟨⟨s, i⟩, j⟩ = xs i j := rfl

variable (R : Type u) [CommRing R] (sig)

/-- Independent semantic primitive operations on all coefficient algebras. -/
structure NaturalStructure (R : Type u) [CommRing R] (sig : Signature.{u})
    (rank : sig.SortType → ℕ) where
  total (f : sig.Total) : NaturalMap R
    (InputCoordinate rank (sig.totalArity f).inputs) (ULift.{u} (Fin (rank (sig.totalArity f).output)))
  quantity (q : sig.Quantity) : NaturalMap R
    (InputCoordinate rank (sig.quantityArity q).inputs) (ULift.{u} (Fin (rank (sig.quantityArity q).output)))

/-- The coefficient presentation of all primitive total operations and quantities. -/
structure CoefficientStructure (R : Type u) [CommRing R] (sig : Signature.{u})
    (rank : sig.SortType → ℕ) where
  total (f : sig.Total) : Fin (rank (sig.totalArity f).output) →
    MvPolynomial (InputCoordinate rank (sig.totalArity f).inputs) R
  quantity (q : sig.Quantity) : Fin (rank (sig.quantityArity q).output) →
    MvPolynomial (InputCoordinate rank (sig.quantityArity q).inputs) R

variable {R sig rank}

/-- A semantic structure is determined by its independent primitive families. -/
@[ext] theorem NaturalStructure.ext {A B : NaturalStructure R sig rank}
    (ht : A.total = B.total) (hq : A.quantity = B.quantity) : A = B := by
  cases A
  cases B
  cases ht
  cases hq
  rfl

/-- A coefficient structure is determined by all its primitive polynomials. -/
@[ext] theorem CoefficientStructure.ext {A B : CoefficientStructure R sig rank}
    (ht : A.total = B.total) (hq : A.quantity = B.quantity) : A = B := by
  cases A
  cases B
  cases ht
  cases hq
  rfl

/-- Evaluate arbitrary polynomial primitives on every coefficient algebra. -/
def CoefficientStructure.toNatural (A : CoefficientStructure R sig rank) :
    NaturalStructure R sig rank where
  total f := evaluate (fun i => A.total f i.down)
  quantity q := evaluate (fun i => A.quantity q i.down)

/-- Recover every primitive coefficient at its own typed generic input. -/
def NaturalStructure.coefficients (A : NaturalStructure R sig rank) :
    CoefficientStructure R sig rank where
  total f j := extract (A.total f) ⟨j⟩
  quantity q j := extract (A.quantity q) ⟨j⟩

/-- Extracting all primitive coefficients after evaluation is exact. -/
@[simp] theorem CoefficientStructure.coefficients_toNatural
    (A : CoefficientStructure R sig rank) : A.toNatural.coefficients = A := by
  cases A with
  | mk total quantity =>
    dsimp only [toNatural, NaturalStructure.coefficients]
    simp only [extract_evaluate]

/-- Evaluating all extracted coefficients recovers the independent semantic object. -/
@[simp] theorem NaturalStructure.toNatural_coefficients (A : NaturalStructure R sig rank) :
    A.coefficients.toNatural = A := by
  cases A with
  | mk total quantity =>
    dsimp only [coefficients, CoefficientStructure.toNatural]
    congr 1
    · funext f
      apply NaturalMap.ext
      intro S inst alg
      funext x ⟨j⟩
      exact evaluate_extract_apply (total f) S x ⟨j⟩
    · funext q
      apply NaturalMap.ext
      intro S inst alg
      funext x ⟨j⟩
      exact evaluate_extract_apply (quantity q) S x ⟨j⟩

/-- The structural form of generic coefficient extraction, with no finite-symbol assumption. -/
def structurePolynomialEquiv :
    CoefficientStructure R sig rank ≃ NaturalStructure R sig rank where
  toFun := CoefficientStructure.toNatural
  invFun := NaturalStructure.coefficients
  left_inv := CoefficientStructure.coefficients_toNatural
  right_inv := NaturalStructure.toNatural_coefficients

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- Evaluate the independent natural primitives in the actual Part I structure type. -/
def NaturalStructure.toStructure (A : NaturalStructure R sig rank)
    (S : Type u) [CommRing S] [Algebra R S] : Structure sig where
  carrier s := Fin (rank s) → S
  total f xs j := (A.total f).app S (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p
  quantity q xs j := (A.quantity q).app S (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩

/-- The total-operation readout is exactly the independent natural function. -/
@[simp] theorem NaturalStructure.toStructure_total (A : NaturalStructure R sig rank)
    (S : Type u) [CommRing S] [Algebra R S] (f : sig.Total)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.totalArity f).inputs) :
    (A.toStructure S).total f xs =
      (fun j => (A.total f).app S (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩) := rfl

/-- Quantities retain their independently supplied natural functions as well. -/
@[simp] theorem NaturalStructure.toStructure_quantity (A : NaturalStructure R sig rank)
    (S : Type u) [CommRing S] [Algebra R S] (q : sig.Quantity)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.quantityArity q).inputs) :
    (A.toStructure S).quantity q xs =
      (fun j => (A.quantity q).app S (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩) := rfl

/-- Every algebra map induces an actual structure-preserving carrier map. -/
def NaturalStructure.structureMap (A : NaturalStructure R sig rank)
    {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) : StructureMap (A.toStructure S) (A.toStructure T) where
  onSort _ x := f ∘ x
  total_comm op xs := by
    funext j
    exact (A.total op).naturality f (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p
  quantity_comm q xs := by
    funext j
    exact (A.quantity q).naturality f (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩

end SHIGURE.PolynomialRealizations
