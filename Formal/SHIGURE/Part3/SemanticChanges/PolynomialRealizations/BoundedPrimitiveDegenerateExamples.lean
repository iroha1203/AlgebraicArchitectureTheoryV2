import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.DegenerateModelExamples

/-! # Bounded charts with nullary primitives, zero rank and zero rings

Constant monomials survive degree zero. Zero-rank carriers permit infinitely
many primitive symbols under the same chart API. Neither the general bounds
nor their inverse correspondence require a nonzero coefficient ring.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.BoundedPrimitiveDegenerateExamples

open MvPolynomial DegenerateModelExamples

/-- All nullary primitives have total degree at most zero. -/
def constantBounds : PrimitiveDegreeBounds nullarySignature := ⟨fun _ => 0, fun _ => 0⟩

/-- The independent constant natural functions satisfy these bounds over every ring. -/
theorem nullary_hasConstantBounds (R : Type) [CommRing R] (c : R) :
    (nullaryNatural R c).HasDegreeBounds constantBounds := by
  constructor
  · intro f j
    rw [mem_restrictTotalDegree]
    change (C c : MvPolynomial
      (InputCoordinate (sig := nullarySignature) (fun _ => 1) []) R).totalDegree ≤ 0
    rw [totalDegree_C]
  · intro q j
    rw [mem_restrictTotalDegree]
    change (C c : MvPolynomial
      (InputCoordinate (sig := nullarySignature) (fun _ => 1) []) R).totalDegree ≤ 0
    rw [totalDegree_C]

/-- The general inverse constructs the complete nullary constant coefficient array. -/
def constantArray (R : Type) [CommRing R] (c : R) :
    BoundedPrimitiveCoefficientIndex (fun _ => 1) constantBounds → R :=
  (boundedPrimitivePolynomialEquiv constantBounds).symm
    ⟨nullaryNatural R c, nullary_hasConstantBounds R c⟩

/-- Degree-zero recovery retains every original constant natural operation. -/
theorem constantArray_recovers (R : Type) [CommRing R] (c : R) :
    (boundedPrimitivePolynomialEquiv constantBounds (constantArray R c)).val =
      nullaryNatural R c :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv constantBounds).apply_symm_apply
    ⟨nullaryNatural R c, nullary_hasConstantBounds R c⟩)

/-- The same degree-zero array construction accepts the zero coefficient ring. -/
def zeroRingArray : BoundedPrimitiveCoefficientIndex (fun _ => 1) constantBounds → ZMod 1 :=
  constantArray (ZMod 1) 1

/-- Zero-ring recovery uses the original independent natural primitives as well. -/
theorem zeroRingArray_recovers :
    (boundedPrimitivePolynomialEquiv constantBounds zeroRingArray).val =
      nullaryNatural (ZMod 1) 1 := constantArray_recovers (ZMod 1) 1

/-- The infinitely many actual total and quantity symbols may all have degree bound zero. -/
def zeroRankBounds : PrimitiveDegreeBounds zeroRankSignature := ⟨fun _ => 0, fun _ => 0⟩

/-- Empty output coordinates satisfy the same bound predicate for every primitive symbol. -/
theorem zeroRank_hasBounds (R : Type) [CommRing R] :
    (zeroRankModel R).val.HasDegreeBounds zeroRankBounds :=
  ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩

/-- The full general inverse accepts an actual structure with infinitely many primitives. -/
def infinitePrimitiveArray (R : Type) [CommRing R] :
    BoundedPrimitiveCoefficientIndex (fun _ => 0) zeroRankBounds → R :=
  (boundedPrimitivePolynomialEquiv zeroRankBounds).symm
    ⟨(zeroRankModel R).val, zeroRank_hasBounds R⟩

/-- Evaluating that inverse recovers the whole independent infinite-primitive structure. -/
theorem infinitePrimitiveArray_recovers (R : Type) [CommRing R] :
    (boundedPrimitivePolynomialEquiv zeroRankBounds (infinitePrimitiveArray R)).val =
      (zeroRankModel R).val :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv zeroRankBounds).apply_symm_apply
    ⟨(zeroRankModel R).val, zeroRank_hasBounds R⟩)

end SHIGURE.PolynomialRealizations.BoundedPrimitiveDegenerateExamples
