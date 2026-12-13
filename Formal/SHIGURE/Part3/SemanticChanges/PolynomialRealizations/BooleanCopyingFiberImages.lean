import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BooleanCopyingTriple
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CopyingTripleFiberImages
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

/-! # The one-point and two-point actual fibers of the Boolean copying map

Every image is the image of the map between mathlib's actual scheme-theoretic
fibers. Its finiteness follows from the actual target fiber's Boolean label
equivalence. Residue evaluation is used only through the proved equivalence
with that fiber image.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying

/-- The concrete Boolean coefficient type is a field because two is prime. -/
instance booleanFieldField : Field BooleanField.{u} := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  infer_instance

/-- The affine prime-spectrum basis is read on an actual spectrum scheme through an explicitly typed open. -/
private theorem exists_basicOpen_subset {R : Type u} [CommRing R]
    (U : (Spec (CommRingCat.of R)).Opens) (p : PrimeSpectrum R)
    (hp : (show Spec (CommRingCat.of R) from p) ∈ U) :
    ∃ f : R, p ∈ PrimeSpectrum.basicOpen f ∧
      ∀ q : PrimeSpectrum R, q ∈ PrimeSpectrum.basicOpen f →
        (show Spec (CommRingCat.of R) from q) ∈ U := by
  let V : TopologicalSpace.Opens (PrimeSpectrum R) := U
  obtain ⟨W, ⟨f, rfl⟩, hpf, hfU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    V.isOpen p hp
  exact ⟨f, hpf, fun q hq => hfU hq⟩

/-- The image of the actual map on the original scheme-theoretic fiber. -/
abbrev BooleanFiberImage (p : PrimeSpectrum BooleanProductRing.{u}) :=
  Set.range (fun z : (constantSchemeOver BooleanBase.{u} (ULift.{u} ℕ)).hom.fiber p =>
    schemeFiberMap booleanProductSchemeMap p z)

/-- The actual target fiber is Boolean, so the actual fiber image is finite. -/
instance booleanFiberImageFinite (p : PrimeSpectrum BooleanProductRing.{u}) :
    Finite (BooleanFiberImage p) := by
  letI : Finite ((constantSchemeOver BooleanBase.{u} (ULift.{u} Bool)).hom.fiber p) :=
    Finite.of_equiv (ULift.{u} Bool) (constantFiberLabelsEquiv BooleanBase (ULift Bool) p).symm
  infer_instance

/-- The finite image cardinality is taken on the actual scheme-theoretic fiber map. -/
def booleanFiberImageCard (p : PrimeSpectrum BooleanProductRing.{u}) : ℕ :=
  Nat.card (BooleanFiberImage p)

/-- The proved actual-fiber/residue equivalence transports the whole finite image cardinality. -/
theorem booleanFiberImageCard_eq_residueCard (p : PrimeSpectrum BooleanProductRing.{u}) :
    booleanFiberImageCard p = Nat.card (Set.range (residueValue booleanProductSheafMap p)) :=
  Nat.card_congr (schemeFiberImageEquivResidue booleanProductSchemeMap p)

/-- The only Boolean label other than true is the original false label. -/
private theorem liftedBool_eq_false_of_ne_true (b : ULift.{u} Bool)
    (hb : b ≠ ULift.up true) : b = ULift.up false := by
  rcases b with ⟨b⟩
  cases b
  · rfl
  · exact False.elim (hb rfl)

/-- A vanishing original coordinate idempotent forces the actual residue value to be false. -/
theorem booleanProduct_value_of_idempotent_mem
    (p : PrimeSpectrum BooleanProductRing.{u}) (n : ULift.{u} ℕ)
    (he : coordinateIdempotent BooleanField n.down ∈ p.asIdeal) :
    residueValue booleanProductSheafMap p n = ULift.up false := by
  apply liftedBool_eq_false_of_ne_true
  intro h
  exact ((booleanProductSheafMap_true_iff p n).mp h) he

/-- All original input labels map to false at the generated maximal point. -/
theorem specialPrime_value (n : ULift.{u} ℕ) :
    residueValue booleanProductSheafMap (specialPrime BooleanField) n = ULift.up false :=
  booleanProduct_value_of_idempotent_mem _ n (coordinateIdempotent_mem_specialPrime BooleanField n.down)

/-- The named input maps to true at its actual coordinate evaluation point. -/
theorem coordinatePrime_value_same (m : ℕ) :
    residueValue booleanProductSheafMap (coordinatePrime BooleanField m) (ULift.up m) =
      ULift.up true := by
  apply (booleanProductSheafMap_true_iff _ _).mpr
  change coordinateIdempotent BooleanField m m ≠ 0
  simp

/-- Every distinct original input maps to false at that same coordinate point. -/
theorem coordinatePrime_value_ne (m : ℕ) (n : ULift.{u} ℕ) (hn : n.down ≠ m) :
    residueValue booleanProductSheafMap (coordinatePrime BooleanField m) n =
      ULift.up false := by
  apply booleanProduct_value_of_idempotent_mem
  change coordinateIdempotent BooleanField n.down m = 0
  exact coordinateIdempotent_ne BooleanField n.down m hn.symm

/-- The original residue map at the generated maximal point has image exactly one element. -/
theorem specialPrime_residueImage_card :
    Nat.card (Set.range (residueValue booleanProductSheafMap (specialPrime BooleanField.{u}))) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨ULift.up false, ⟨ULift.up 0, specialPrime_value (ULift.up 0)⟩⟩, ?_⟩
  rintro ⟨y, ⟨n, rfl⟩⟩
  apply Subtype.ext
  exact specialPrime_value n

/-- The generated maximal point has a one-point image in the actual scheme-theoretic fiber. -/
theorem specialPrime_fiberImage_card :
    booleanFiberImageCard (specialPrime BooleanField.{u}) = 1 := by
  rw [booleanFiberImageCard_eq_residueCard]
  exact specialPrime_residueImage_card

/-- At each coordinate point the original residue map attains both original Boolean labels. -/
theorem coordinatePrime_residue_surjective (m : ℕ) :
    Function.Surjective (residueValue booleanProductSheafMap (coordinatePrime BooleanField.{u} m)) := by
  rintro ⟨b⟩
  cases b
  · exact ⟨ULift.up (m + 1), coordinatePrime_value_ne m (ULift.up (m + 1)) (Nat.succ_ne_self m)⟩
  · exact ⟨ULift.up m, coordinatePrime_value_same m⟩

/-- The original residue image at a coordinate point contains exactly the two Boolean labels. -/
theorem coordinatePrime_residueImage_card (m : ℕ) :
    Nat.card (Set.range (residueValue booleanProductSheafMap (coordinatePrime BooleanField.{u} m))) = 2 := by
  have hr : Set.range (residueValue booleanProductSheafMap (coordinatePrime BooleanField.{u} m)) =
      Set.univ := Set.range_eq_univ.mpr (coordinatePrime_residue_surjective m)
  calc
    Nat.card (Set.range (residueValue booleanProductSheafMap (coordinatePrime BooleanField m))) =
        Nat.card (ULift.{u} Bool) :=
      Nat.card_congr ((Equiv.setCongr hr).trans (Equiv.Set.univ _))
    _ = 2 := by simp [Nat.card_eq_fintype_card]

/-- Every actual coordinate scheme-theoretic fiber has a two-point image. -/
theorem coordinatePrime_fiberImage_card (m : ℕ) :
    booleanFiberImageCard (coordinatePrime BooleanField.{u} m) = 2 := by
  rw [booleanFiberImageCard_eq_residueCard]
  exact coordinatePrime_residueImage_card m

/-- Every basic open containing the generated maximal point contains a two-image actual fiber. -/
theorem every_basic_neighborhood_has_two_image_fiber (f : BooleanProductRing.{u})
    (hf : specialPrime BooleanField ∈ PrimeSpectrum.basicOpen f) :
    ∃ q ∈ PrimeSpectrum.basicOpen f, booleanFiberImageCard q = 2 := by
  obtain ⟨m, hm⟩ := exists_coordinatePrime_in_basicOpen BooleanField (specialPrime BooleanField) f hf
  exact ⟨coordinatePrime BooleanField m, hm, coordinatePrime_fiberImage_card m⟩

/-- Every original open neighborhood contains a coordinate point with its two-image actual fiber. -/
theorem every_open_neighborhood_has_coordinate
    (U : BooleanBase.{u}.Opens)
    (hp : (show BooleanBase.{u} from specialPrime BooleanField) ∈ U) :
    ∃ m, (show BooleanBase.{u} from coordinatePrime BooleanField m) ∈ U := by
  obtain ⟨f, hpf, hfU⟩ := exists_basicOpen_subset U (specialPrime BooleanField) hp
  obtain ⟨m, hm⟩ := exists_coordinatePrime_in_basicOpen BooleanField (specialPrime BooleanField) f hpf
  exact ⟨m, hfU (coordinatePrime BooleanField m) hm⟩

/-- The two-image fiber occurs in every open neighborhood of the generated maximal point. -/
theorem every_open_neighborhood_has_two_image_fiber
    (U : BooleanBase.{u}.Opens)
    (hp : (show BooleanBase.{u} from specialPrime BooleanField) ∈ U) :
    ∃ q : BooleanBase.{u}, q ∈ U ∧ booleanFiberImageCard q = 2 := by
  obtain ⟨m, hm⟩ := every_open_neighborhood_has_coordinate U hp
  exact ⟨coordinatePrime BooleanField m, hm, coordinatePrime_fiberImage_card m⟩

end SHIGURE.SemanticChanges.BooleanCopying
