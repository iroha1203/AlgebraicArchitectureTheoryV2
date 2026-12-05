import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BooleanCopyingNonconstantTriple

/-! # The literal original product and labels in every universe

The public ring equivalence is consumed as the actual prime-spectrum
homeomorphism. The natural and Boolean label equivalences are consumed in the
fiber readout. Original product-ring points and original open neighborhoods
therefore retain the actual mixed-triple conclusions for arbitrary native
comparator carriers in the chosen universe.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying

/-- The literal original product ring's spectrum is the spectrum of the lifted presentation by the actual ring equivalence. -/
def literalSpectrumHomeomorph :
    PrimeSpectrum BooleanProductRing.{u} ≃ₜ PrimeSpectrum (ℕ → ZMod 2) :=
  PrimeSpectrum.homeomorphOfRingEquiv booleanProductRingEquiv

/-- The generated maximal point, expressed in the literal original product ring. -/
def literalSpecialPrime : PrimeSpectrum (ℕ → ZMod 2) :=
  literalSpectrumHomeomorph.{u} (specialPrime BooleanField)

/-- The literal special point remains maximal under the actual ring isomorphism. -/
theorem literalSpecialPrime_isMaximal : literalSpecialPrime.{u}.asIdeal.IsMaximal := by
  letI := specialPrime_isMaximal BooleanField.{u}
  exact Ideal.comap_isMaximal_of_surjective booleanProductRingEquiv.symm.toRingHom
    booleanProductRingEquiv.symm.surjective

/-- The literal original finite-support ideal is contained in the generated literal maximal point. -/
theorem finiteSupportIdeal_le_literalSpecialPrime :
    finiteSupportIdeal (ZMod 2) ≤ literalSpecialPrime.{u}.asIdeal := by
  intro f hf
  change booleanProductRingEquiv.symm f ∈ (specialPrime BooleanField.{u}).asIdeal
  apply finiteSupportIdeal_le_specialPrime BooleanField
  apply (mem_finiteSupportIdeal BooleanField _).mpr
  have hs : Function.support (booleanProductRingEquiv.symm f) = Function.support f := by
    ext n
    change (ULift.up (f n) : BooleanField.{u}) ≠ 0 ↔ f n ≠ 0
    constructor
    · intro hn hz
      exact hn (congrArg ULift.up hz)
    · intro hn hz
      exact hn (congrArg ULift.down hz)
  rw [hs]
  exact (mem_finiteSupportIdeal (ZMod 2) f).mp hf

/-- The original natural and Boolean labels read the same actual residue-fiber map over the literal point. -/
def literalResidueValue (p : PrimeSpectrum (ℕ → ZMod 2)) (n : ℕ) : Bool :=
  booleanLabelsEquiv (residueValue booleanProductSheafMap
    (literalSpectrumHomeomorph.{u}.symm p) (naturalLabelsEquiv.symm n))

/-- Lowering the actual source and target labels gives an equivalence of the whole original image. -/
def literalResidueImageEquiv (p : PrimeSpectrum (ℕ → ZMod 2)) :
    Set.range (residueValue booleanProductSheafMap (literalSpectrumHomeomorph.{u}.symm p)) ≃
      Set.range (literalResidueValue.{u} p) :=
  rangeEquivOfSquare
    (residueValue booleanProductSheafMap (literalSpectrumHomeomorph.{u}.symm p))
    (literalResidueValue.{u} p) naturalLabelsEquiv booleanLabelsEquiv (by
      intro n
      change booleanLabelsEquiv (residueValue booleanProductSheafMap _
        (naturalLabelsEquiv.symm (naturalLabelsEquiv n))) = _
      rw [Equiv.symm_apply_apply])

/-- The actual scheme-theoretic fiber image over the literal special point has one element. -/
theorem literal_special_actualFiber_image_one :
    booleanFiberImageCard (literalSpectrumHomeomorph.{u}.symm literalSpecialPrime.{u}) = 1 := by
  rw [show literalSpectrumHomeomorph.{u}.symm literalSpecialPrime.{u} = specialPrime BooleanField.{u} from
    literalSpectrumHomeomorph.{u}.symm_apply_apply _]
  exact specialPrime_fiberImage_card

/-- The literal natural-to-Boolean fiber readout also has a one-point image at the same literal maximal point. -/
theorem literal_special_residue_image_one :
    Nat.card (Set.range (literalResidueValue.{u} literalSpecialPrime.{u})) = 1 := by
  have actual := literal_special_actualFiber_image_one.{u}
  rw [booleanFiberImageCard_eq_residueCard] at actual
  exact (Nat.card_congr (literalResidueImageEquiv.{u} literalSpecialPrime.{u})).symm.trans actual

/-- An original open neighborhood is pulled back along the actual ring-induced spectrum homeomorphism. -/
def liftLiteralOpen (U : TopologicalSpace.Opens (PrimeSpectrum (ℕ → ZMod 2))) :
    BooleanBase.{u}.Opens :=
  ⟨literalSpectrumHomeomorph.{u} ⁻¹' U, U.isOpen.preimage literalSpectrumHomeomorph.{u}.continuous⟩

/-- Every literal basic-open neighborhood contains a point with a two-image actual scheme-theoretic fiber. -/
theorem literal_every_basic_neighborhood_has_two_image_fiber
    (f : ℕ → ZMod 2) (hp : literalSpecialPrime.{u} ∈ PrimeSpectrum.basicOpen f) :
    ∃ q ∈ PrimeSpectrum.basicOpen f,
      booleanFiberImageCard (literalSpectrumHomeomorph.{u}.symm q) = 2 := by
  have hplift : specialPrime BooleanField.{u} ∈
      PrimeSpectrum.basicOpen (booleanProductRingEquiv.symm f) :=
    (PrimeSpectrum.mem_basicOpen f literalSpecialPrime.{u}).mp hp
  obtain ⟨q, hq, hcard⟩ :=
    every_basic_neighborhood_has_two_image_fiber (booleanProductRingEquiv.symm f) hplift
  refine ⟨literalSpectrumHomeomorph q, ?_, ?_⟩
  · exact (PrimeSpectrum.mem_basicOpen f (literalSpectrumHomeomorph q)).mpr
      ((PrimeSpectrum.mem_basicOpen _ q).mp hq)
  · rw [literalSpectrumHomeomorph.symm_apply_apply]
    exact hcard

/-- Every literal original open neighborhood contains a two-image actual fiber under the explicit ring identification. -/
theorem literal_every_open_neighborhood_has_two_image_fiber
    (U : TopologicalSpace.Opens (PrimeSpectrum (ℕ → ZMod 2))) (hp : literalSpecialPrime.{u} ∈ U) :
    ∃ q ∈ U, booleanFiberImageCard (literalSpectrumHomeomorph.{u}.symm q) = 2 := by
  have hplift : (show BooleanBase.{u} from specialPrime BooleanField) ∈ liftLiteralOpen U := hp
  obtain ⟨q, hq, hcard⟩ := every_open_neighborhood_has_two_image_fiber (liftLiteralOpen U) hplift
  refine ⟨literalSpectrumHomeomorph q, hq, ?_⟩
  rw [literalSpectrumHomeomorph.symm_apply_apply]
  exact hcard

/-- On every original open neighborhood, the actual mixed triple is nonisomorphic to every native constant triple in any chosen universe. -/
theorem literal_no_constant_triple_on_neighborhood
    (U : TopologicalSpace.Opens (PrimeSpectrum (ℕ → ZMod 2))) (hp : literalSpecialPrime.{u} ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty (CopyingTheory.PrimitiveComparison (restrictedBooleanTriple (liftLiteralOpen U))
      (constantPrimitiveTriple (liftLiteralOpen U).toScheme f)) :=
  no_constant_triple_on_neighborhood (liftLiteralOpen U) hp X Y f

/-- The same literal-neighborhood assertion holds for the original actual comma-object isomorphisms. -/
theorem literal_no_constant_triple_commaIso_on_neighborhood
    (U : TopologicalSpace.Opens (PrimeSpectrum (ℕ → ZMod 2))) (hp : literalSpecialPrime.{u} ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((restrictedBooleanTriple (liftLiteralOpen U)).toComma ≅
      (constantPrimitiveTriple (liftLiteralOpen U).toScheme f).toComma) :=
  no_constant_triple_commaIso_on_neighborhood (liftLiteralOpen U) hp X Y f

/-- Every original comparison-core arrow is excluded on the same literal neighborhood and arbitrary native comparator. -/
theorem literal_no_constant_triple_coreHom_on_neighborhood
    (U : TopologicalSpace.Opens (PrimeSpectrum (ℕ → ZMod 2))) (hp : literalSpecialPrime.{u} ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((restrictedBooleanTriple (liftLiteralOpen U)).toCore ⟶
      (constantPrimitiveTriple (liftLiteralOpen U).toScheme f).toCore) :=
  no_constant_triple_coreHom_on_neighborhood (liftLiteralOpen U) hp X Y f

end SHIGURE.SemanticChanges.BooleanCopying
