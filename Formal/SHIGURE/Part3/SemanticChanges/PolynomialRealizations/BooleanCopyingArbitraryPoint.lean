import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BooleanCopyingOriginalScheme

/-! # Example 7.10(c) at every point over the finite-support ideal

## Implementation notes

The point of the original spectrum is arbitrary. Containment of the finite-support
ideal kills all coordinate idempotents, so the argument also applies to the maximal
point chosen in the original construction. The existence of a coordinate kernel
in a basic neighborhood only uses membership of the point in that neighborhood.

We evaluate the original relabeled sheaf map to retain the named input and output
labels. Image sizes refer to the represented scheme fibers. The comparison with
a constant function uses the actual restriction to the open and its residue tests,
so the two endpoint isomorphisms can vary over that open.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory
open SHIGURE.Copying

/-- Example 7.10(c), API for `originalSheafMap`. Base change and the two constant
label isomorphisms recover the original residue value at any point and input. -/
private theorem original_residue_value (p : OriginalBase) (n : ℕ) :
    residueValue originalSheafMap p n =
      (residueValue booleanProductSheafMap (literalOriginalBaseIso.hom p) (ULift.up n)).down := by
  change residueValue (constantCarrierMap OriginalBase naturalLabelsEquiv.{0}.symm ≫
    booleanSheafMapOver literalOriginalBaseIso.hom ≫
    constantCarrierMap OriginalBase booleanLabelsEquiv.{0}) p n = _
  rw [residueValue_comp, residueValue_comp, residueValue_constantCarrierMap,
    residueValue_constantCarrierMap]
  exact congrArg ULift.down
    (residueValue_changeConstantMapBase literalOriginalBaseIso.hom booleanProductSchemeMap p
      (ULift.up n))

/-- Example 7.10(c), API for `booleanProductRingEquiv`. The coefficient of the
true label lowers to the same coordinate idempotent in the literal product. -/
private theorem lower_coordinate_idempotent (n : ℕ) :
    booleanProductRingEquiv.{0} (coordinateIdempotent BooleanField n) =
      coordinateIdempotent (ZMod 2) n := by
  funext m
  rw [booleanProductRingEquiv_apply]
  by_cases h : m = n
  · subst m
    exact (congrArg ULift.down (coordinateIdempotent_same BooleanField.{0} n)).trans
      (coordinateIdempotent_same (ZMod 2) n).symm
  · exact (congrArg ULift.down (coordinateIdempotent_ne BooleanField.{0} n m h)).trans
      (coordinateIdempotent_ne (ZMod 2) n m h).symm

/-- Example 7.10(c). Containment of the finite-support ideal in the given prime
forces every input of the original sheaf arrow to have the false label. -/
theorem original_value_false_of_finite_support (p : OriginalBase)
    (hp : finiteSupportIdeal (ZMod 2) ≤ p.asIdeal) (n : ℕ) :
    residueValue originalSheafMap p n = false := by
  have he : coordinateIdempotent BooleanField n ∈ (literalOriginalBaseIso.hom p).asIdeal := by
    change booleanProductRingEquiv.{0} (coordinateIdempotent BooleanField n) ∈ p.asIdeal
    rw [lower_coordinate_idempotent]
    exact hp (coordinateIdempotent_mem_finiteSupportIdeal (ZMod 2) n)
  rw [original_residue_value]
  exact congrArg ULift.down (booleanProduct_value_of_idempotent_mem _ (ULift.up n) he)

/-- Example 7.10(c). The original scheme fiber has a singleton image at every
prime containing the finite-support ideal, in particular at every such maximal ideal. -/
theorem original_fiber_image_one_of_finite_support (p : OriginalBase)
    (hp : finiteSupportIdeal (ZMod 2) ≤ p.asIdeal) :
    Nat.card (Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber p =>
      schemeFiberMap originalSchemeMap p z)) = 1 := by
  rw [Nat.card_congr (schemeFiberImageEquivResidue originalSchemeMap p), originalSchemeMap_sheaf]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨false, ⟨0, original_value_false_of_finite_support p hp 0⟩⟩, ?_⟩
  rintro ⟨y, ⟨n, rfl⟩⟩
  exact Subtype.ext (original_value_false_of_finite_support p hp n)

/-- Example 7.10(c), API for `literalOriginalBaseIso`. Evaluation at the same
index on the two coefficient rings gives corresponding kernels. -/
private theorem original_coordinate_prime_map (m : ℕ) :
    literalOriginalBaseIso.hom (coordinatePrime (ZMod 2) m) = coordinatePrime BooleanField m := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  change ∀ f : BooleanProductRing.{0}, (f m).down = 0 ↔ f m = 0
  intro f
  exact ⟨fun h => congrArg ULift.up h, fun h => congrArg ULift.down h⟩

/-- Example 7.10(c). Every basic open containing the given point contains an
evaluation kernel with the stated value of the defining function, both original
labels on the indicated inputs, and a two-point scheme fiber image. -/
theorem original_basic_neighborhood_coordinate (p : OriginalBase) (r : ℕ → ZMod 2)
    (hr : p ∈ PrimeSpectrum.basicOpen r) :
    ∃ m : ℕ, r m = 1 ∧ coordinatePrime (ZMod 2) m ∈ PrimeSpectrum.basicOpen r ∧
      residueValue originalSheafMap (coordinatePrime (ZMod 2) m) m = true ∧
      (∀ n : ℕ, n ≠ m → residueValue originalSheafMap (coordinatePrime (ZMod 2) m) n = false) ∧
      Nat.card (Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber
          (coordinatePrime (ZMod 2) m) =>
        schemeFiberMap originalSchemeMap (coordinatePrime (ZMod 2) m) z)) = 2 := by
  obtain ⟨m, hm⟩ := exists_coordinatePrime_in_basicOpen (ZMod 2) p r hr
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by
    change ∀ x : Fin 2, x ≠ 0 → x = 1
    decide
  refine ⟨m, one (r m) ((coordinatePrime_mem_basicOpen (ZMod 2) m r).mp hm), hm, ?_, ?_, ?_⟩
  · rw [original_residue_value, original_coordinate_prime_map]
    exact congrArg ULift.down (coordinatePrime_value_same.{0} m)
  · intro n hn
    rw [original_residue_value, original_coordinate_prime_map]
    exact congrArg ULift.down (coordinatePrime_value_ne.{0} m (ULift.up n) hn)
  · rw [Nat.card_congr (originalFiberImageEquiv (coordinatePrime (ZMod 2) m)),
      original_coordinate_prime_map]
    exact coordinatePrime_fiberImage_card m

/-- Example 7.10(c), API for `originalRestrictedTriple`. A comparison identifies
the image of each original scheme fiber over the open with the image of the
same native function, by restriction and the residue comparison square. -/
private theorem original_fiber_card_of_comparison (U : OriginalBase.Opens)
    {X Y : Type} {f : X → Y}
    (C : CopyingTheory.PrimitiveComparison (originalRestrictedTriple U)
      (constantPrimitiveTriple U.toScheme f)) (p : OriginalBase) (hp : p ∈ U) :
    Nat.card (Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber p =>
      schemeFiberMap originalSchemeMap p z)) = Nat.card (Set.range f) := by
  let x : U.toScheme := ⟨p, hp⟩
  have hx : residueValue (originalRestrictedSheafMap U) x =
      residueValue (constantSchemeSheafMap originalSchemeMap) p := by
    rw [originalRestrictedSheafMap_eq_restriction, ← originalSchemeMap_sheaf,
      constantSchemeSheafMap_baseChange]
    exact funext (residueValue_changeConstantMapBase U.ι originalSchemeMap x)
  rw [Nat.card_congr (schemeFiberImageEquivResidue originalSchemeMap p), ← hx]
  exact Nat.card_congr (comparisonNativeRangeEquiv (originalRestrictedSheafMap U) f C x)

/-- Example 7.10(c). On any open neighborhood of a prime containing the
finite-support ideal, no endpoint isomorphisms identify the restricted triple
with the constant realization of any single function. -/
theorem original_no_constant_triple_of_finite_support (p : OriginalBase)
    (hp : finiteSupportIdeal (ZMod 2) ≤ p.asIdeal) (U : OriginalBase.Opens) (hU : p ∈ U)
    (X Y : Type) (f : X → Y) :
    IsEmpty (CopyingTheory.PrimitiveComparison (originalRestrictedTriple U)
      (constantPrimitiveTriple U.toScheme f)) := by
  refine ⟨fun C => ?_⟩
  let V : TopologicalSpace.Opens (PrimeSpectrum (ℕ → ZMod 2)) := U
  obtain ⟨_, ⟨r, rfl⟩, hr, hrU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp V.isOpen p hU
  obtain ⟨m, _, hm, _, _, htwo⟩ := original_basic_neighborhood_coordinate p r hr
  have fromP := original_fiber_card_of_comparison U C p hU
  have fromQ := original_fiber_card_of_comparison U C (coordinatePrime (ZMod 2) m) (hrU hm)
  rw [original_fiber_image_one_of_finite_support p hp] at fromP
  rw [htwo] at fromQ
  exact (by decide : (1 : ℕ) ≠ 2) (fromP.trans fromQ.symm)

/-- Example 7.10(c) at the chosen maximal point. Every basic neighborhood
contains a coordinate kernel distinguished from that point by the same input
of the original sheaf arrow. Containment follows from the construction of the point. -/
theorem original_special_basic_neighborhood_distinct_values (r : ℕ → ZMod 2)
    (hr : originalSpecialPoint ∈ PrimeSpectrum.basicOpen r) :
    ∃ m : ℕ, coordinatePrime (ZMod 2) m ∈ PrimeSpectrum.basicOpen r ∧
      residueValue originalSheafMap originalSpecialPoint m ≠
        residueValue originalSheafMap (coordinatePrime (ZMod 2) m) m := by
  obtain ⟨m, _, hm, htrue, _, _⟩ := original_basic_neighborhood_coordinate originalSpecialPoint r hr
  refine ⟨m, hm, ?_⟩
  rw [original_value_false_of_finite_support originalSpecialPoint
    finiteSupportIdeal_le_originalSpecialPoint, htrue]
  decide

end SHIGURE.SemanticChanges.BooleanCopying
