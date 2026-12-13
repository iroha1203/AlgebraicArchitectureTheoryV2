import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels
import Mathlib.Data.ZMod.Basic

/-! # Rank-zero, empty-sort and zero-ring actual models

The polynomial realization permits zero ranks, no sorts, and the zero ring.
The rank-zero example even has infinitely many primitive symbols. A separate
rank-one nullary constant shows that these cases are compatible with nonzero
coefficients and with actual scalar reduction to the zero ring.

## Implementation notes

Operations are supplied independently as natural semantic functions. Empty
output coordinates use elimination from `Fin 0`; they are not replaced by a
chosen scalar zero. Constants use the coefficient algebra map so that the same
definition applies to every commutative ring, including the zero ring.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.DegenerateModelExamples

open CategoryTheory MvPolynomial

/-- Zero-rank output carriers permit every primitive, even with infinitely many symbols. -/
def zeroRankNatural (R : Type u) [CommRing R] (sig : Signature.{u}) :
    NaturalStructure R sig (fun _ => 0) where
  total _ :=
    { app := fun _ _ _ _ i => Fin.elim0 i.down
      naturality := fun _ _ i => Fin.elim0 i.down }
  quantity _ :=
    { app := fun _ _ _ _ i => Fin.elim0 i.down
      naturality := fun _ _ i => Fin.elim0 i.down }

/-- Empty output coordinates force uniqueness of the independent semantic primitives. -/
theorem zeroRank_natural_eq {R : Type u} [CommRing R] {sig : Signature.{u}}
    (A B : NaturalStructure R sig (fun _ => 0)) : A = B := by
  apply NaturalStructure.ext
  · funext f
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro S inst alg
    funext x i
    exact Fin.elim0 i.down
  · funext q
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro S inst alg
    funext x i
    exact Fin.elim0 i.down

/-- Countably many unary totals and nullary quantities share a zero-rank sort. -/
def zeroRankSignature : Signature.{0} where
  SortType := Unit
  Total := ℕ
  Rel := Empty
  Partial := Empty
  Quantity := ℕ
  totalArity _ := ⟨[()], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[], ()⟩

/-- The rank-zero theory adds no Laws to its infinite primitive vocabulary. -/
def zeroRankTheory : Theory.{0} :=
  ⟨zeroRankSignature, Empty, fun name => nomatch name⟩

/-- The rank-zero example of Theorem 7.8 has countably many operations but no relation symbols. -/
instance : IsEmpty zeroRankTheory.signature.Rel := ⟨fun r => nomatch r⟩
/-- In the rank-zero example of Theorem 7.8, all unary operations and nullary quantities are total,
with no partial symbols to interpret. -/
instance : IsEmpty zeroRankTheory.signature.Partial := ⟨fun p => nomatch p⟩

/-- The actual model construction accepts zero rank over every commutative ring. -/
def zeroRankModel (R : Type) [CommRing R] : NaturalModel R zeroRankTheory (fun _ => 0) :=
  ⟨zeroRankNatural R zeroRankSignature, fun _ _ _ name => nomatch name⟩

/-- A rank-zero actual carrier is the singleton empty tuple, not an empty carrier. -/
theorem zeroRank_carrier_unique (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S]
    (x y : ((zeroRankModel R).evaluate S).obj.carrier ()) : x = y := by
  funext j
  exact Fin.elim0 j

/-- The zero-rank carrier is inhabited even when no output coordinate can be read. -/
theorem zeroRank_carrier_nonempty (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S] :
    Nonempty (((zeroRankModel R).evaluate S).obj.carrier ()) :=
  ⟨fun j => Fin.elim0 j⟩

/-- A genuinely empty sort vocabulary has no primitive symbols of any kind. -/
def emptySortSignature : Signature.{0} where
  SortType := Empty
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The empty-sort theory is an actual Part I theory with no required Laws. -/
def emptySortTheory : Theory.{0} :=
  ⟨emptySortSignature, Empty, fun name => nomatch name⟩

/-- The empty signature declares no relations, satisfying this hypothesis of Theorem 7.8 even with
no sorts. -/
instance : IsEmpty emptySortTheory.signature.Rel := ⟨fun r => nomatch r⟩
/-- The empty signature also has no partial operations, so the polynomial model of Theorem 7.8 needs
no domain data. -/
instance : IsEmpty emptySortTheory.signature.Partial := ⟨fun p => nomatch p⟩

/-- Independent natural primitives exist for the empty-sort signature. -/
def emptySortNatural (R : Type) [CommRing R] :
    NaturalStructure R emptySortSignature (fun s => nomatch s) where
  total f := nomatch f
  quantity q := nomatch q

/-- Empty sorts are accepted by the existing category of models. -/
def emptySortModel (R : Type) [CommRing R] :
    NaturalModel R emptySortTheory (fun s => nomatch s) :=
  ⟨emptySortNatural R, fun _ _ _ name => nomatch name⟩

/-- With no sorts, all induced scalar-change arrows are the same actual model arrow. -/
theorem emptySort_modelMaps_equal (R : Type) [CommRing R] {S U : Type}
    [CommRing S] [CommRing U] [Algebra R S] [Algebra R U] (f g : S →ₐ[R] U) :
    (emptySortModel R).map f = (emptySortModel R).map g := by
  apply Model.hom_ext
  intro s
  exact nomatch s

/-- Nullary total and quantity primitives both have a rank-one output sort. -/
def nullarySignature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity _ := ⟨[], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[], ()⟩

/-- Constants need no required Laws to be legitimate actual primitive structures. -/
def nullaryTheory : Theory.{0} := ⟨nullarySignature, Empty, fun name => nomatch name⟩

/-- The rank-one example of Theorem 7.8 declares a constant and a quantity with no relations to
interpret. -/
instance : IsEmpty nullaryTheory.signature.Rel := ⟨fun r => nomatch r⟩
/-- Both nullary primitives are total, so the constant model meets the hypothesis on partial
operations in Theorem 7.8. -/
instance : IsEmpty nullaryTheory.signature.Partial := ⟨fun p => nomatch p⟩

/-- A coefficient supplies independent nullary semantic functions on every algebra. -/
def nullaryNatural (R : Type) [CommRing R] (c : R) :
    NaturalStructure R nullarySignature (fun _ => 1) where
  total _ :=
    { app := fun S _ _ _ _ => algebraMap R S c
      naturality := fun f _ _ => f.commutes c }
  quantity _ :=
    { app := fun S _ _ _ _ => algebraMap R S c
      naturality := fun f _ _ => f.commutes c }

/-- Extraction of a nullary semantic total operation recovers its constant polynomial. -/
theorem nullary_total_coefficient (R : Type) [CommRing R] (c : R) :
    (nullaryNatural R c).coefficients.total () 0 = C c := rfl

/-- Extraction retains a nullary quantity's nonzero constant term as well. -/
theorem nullary_quantity_coefficient (R : Type) [CommRing R] (c : R) :
    (nullaryNatural R c).coefficients.quantity () 0 = C c := rfl

/-- The nullary coefficient one is a nonzero polynomial over the integers. -/
theorem nullary_one_coefficient_ne_zero :
    (nullaryNatural ℤ 1).coefficients.total () 0 ≠ 0 := by
  rw [nullary_total_coefficient, map_one]
  exact one_ne_zero

/-- Every coefficient, including one in the zero ring, gives an actual family of models. -/
def nullaryModel (R : Type) [CommRing R] (c : R) :
    NaturalModel R nullaryTheory (fun _ => 1) :=
  ⟨nullaryNatural R c, fun _ _ _ name => nomatch name⟩

/-- Nullary readout in the actual model is the algebra image of the constant. -/
theorem nullary_model_total (R : Type) [CommRing R] (c : R)
    (S : Type) [CommRing S] [Algebra R S] :
    ((nullaryModel R c).evaluate S).obj.total () Assignment.empty 0 = algebraMap R S c := rfl

/-- A nonzero integer constant evaluates to zero in the actual zero-ring model. -/
theorem nullary_one_zeroRing_target :
    ((nullaryModel ℤ 1).evaluate (ZMod 1)).obj.total () Assignment.empty 0 = 0 :=
  Subsingleton.elim _ _

/-- The coefficient ring itself may be the zero ring while its free rank remains one. -/
theorem nullary_one_zeroRing_base :
    ((nullaryModel (ZMod 1) 1).evaluate (ZMod 1)).obj.quantity () Assignment.empty 0 = 0 :=
  Subsingleton.elim _ _

/-- Scalar reduction to the zero ring is an actual model arrow for the nullary constant. -/
def nullary_reductionToZeroRing :
    (nullaryModel ℤ 1).evaluate ℤ ⟶ (nullaryModel ℤ 1).evaluate (ZMod 1) :=
  (nullaryModel ℤ 1).map (Algebra.ofId ℤ (ZMod 1))

/-- Reduction to the zero ring collapses every element of the rank-one carrier. -/
theorem nullary_reductionToZeroRing_apply (x : Fin 1 → ℤ) (j : Fin 1) :
    nullary_reductionToZeroRing.hom.onSort () x j = 0 :=
  Subsingleton.elim _ _

end SHIGURE.PolynomialRealizations.DegenerateModelExamples
