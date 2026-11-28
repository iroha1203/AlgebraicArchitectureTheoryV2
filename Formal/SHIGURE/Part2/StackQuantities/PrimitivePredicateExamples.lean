import Formal.SHIGURE.Part2.StackQuantities.StructureLawTransport
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback
import Formal.SHIGURE.Part2.Schemes.RelativeSpecExamples
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentSheafAlgebras
import Formal.SHIGURE.Part2.Schemes.FppfSubcanonical
import Mathlib.Data.ZMod.Basic

/-! # Nondegenerate tests of primitive quantity predicates

These examples test independent preservation and spanning conditions on
nonzero integer modules. The stack-module examples use the structure sheaf
on every test scheme, with canonical versus zero transition morphisms.

## Implementation notes

Preservation and spanning examples retain the same nonzero integer carriers.
Zero transitions are independently specified raw data, so failure of the
Cartesian and coherence predicates is visible without altering the modules.
The rational skyscraper and the characteristic-two fibre test quasi-coherence
and local splitting on the same nonempty arithmetic base.
-/

namespace SHIGURE.StackQuantities.Examples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open RealizationFamilies
open scoped Classical

noncomputable section

/-- The nonzero integer carrier used to detect failure of the predicates. -/
private abbrev integerPrimitiveModule := ModuleCat.of ℤ ℤ

/-- The identity carrier comparison preserves the nonzero designated section. -/
theorem identityCarrier_preserves :
    (CarrierIso.refl (sectionExampleCarriers integerPrimitiveModule)).Preserves
      (sectionExampleOperations integerPrimitiveModule (1 : ℤ))
      (sectionExampleOperations integerPrimitiveModule (1 : ℤ)) :=
  CarrierIso.preserves_refl _

/-- On the same nonzero carrier, identity cannot identify sections one and zero. -/
theorem identityCarrier_not_preserves_zeroSection :
    ¬ (CarrierIso.refl (sectionExampleCarriers integerPrimitiveModule)).Preserves
      (sectionExampleOperations integerPrimitiveModule (1 : ℤ))
      (sectionExampleOperations integerPrimitiveModule (0 : ℤ)) := by
  intro h
  have value := LinearMap.congr_fun (h PUnit.unit) (1 : ℤ)
  change (1 : ℤ) = 0 at value
  exact one_ne_zero value

/-- A genuine set sort whose free integer module has rank one. -/
private def singletonCarriers : AffineCarriers ℤ PUnit PUnit where
  moduleCarrier _ := integerPrimitiveModule
  setCarrier _ := PUnit

/-- The identity set comparison has the singleton copying row. -/
theorem identityCarrier_preservesCopying :
    (CarrierIso.refl singletonCarriers).PreservesCopying := by
  intro j x
  change Copying.IsCopyRow (Finsupp.single (x : PUnit) (1 : ℤ))
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have : y = x := @Subsingleton.elim PUnit inferInstance _ _
    subst y
    simp [singletonCarriers, IsIdempotentElem]
  · intro y z h
    exact (h (@Subsingleton.elim PUnit inferInstance _ _)).elim
  · simp [singletonCarriers]

/-- Negation is an invertible comparison on the very same primitive carriers. -/
private def negativeSetCarrierIso : CarrierIso singletonCarriers singletonCarriers where
  moduleIso _ := LinearEquiv.refl _ _
  setIso _ := LinearEquiv.neg ℤ

/-- Negation fails idempotence of the copying-row coefficients over the integers. -/
theorem negativeCarrier_not_preservesCopying :
    ¬ negativeSetCarrierIso.PreservesCopying := by
  intro h
  have idem := (h PUnit.unit PUnit.unit).1 PUnit.unit
  change IsIdempotentElem (- (Finsupp.single PUnit.unit (1 : ℤ)) PUnit.unit) at idem
  norm_num [IsIdempotentElem] at idem

/-- One nonzero module input makes spanning nonvacuous. -/
private def integerInput : LawInputs PUnit PEmpty where
  moduleArity := 1
  moduleType _ := .module PUnit.unit
  setArity := 0
  setType := Fin.elim0

/-- The canonical family spans the nonzero integer input. -/
theorem canonicalIntegerGenerators_spans :
    (canonicalInputGenerators (C := sectionExampleCarriers integerPrimitiveModule) integerInput).Spans :=
  canonicalInputGenerators_spans _

/-- Zero vectors retain the same nonempty index type and nonzero input module. -/
private def zeroIntegerGenerators :
    InputGenerators (sectionExampleCarriers integerPrimitiveModule) integerInput where
  Index _ := ℤ
  vector _ _ := 0

/-- A zero generating family fails spanning on that same integer input. -/
theorem zeroIntegerGenerators_not_spans : ¬ zeroIntegerGenerators.Spans := by
  intro h
  have e := h (0 : Fin 1)
  change Submodule.span ℤ (Set.range (fun _ : ℤ => (0 : ℤ))) = ⊤ at e
  have hz : (1 : ℤ) ∈ (⊥ : Submodule ℤ ℤ) := by
    rw [← Submodule.span_zero_singleton]
    rw [show ({0} : Set ℤ) = Set.range (fun _ : ℤ => (0 : ℤ)) from by ext x; simp]
    rw [e]
    trivial
  exact one_ne_zero hz

/-- A nonempty constant groupoid supplies a test object over every scheme. -/
private def singletonStack :
    Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0,0} :=
  ((Functor.const Scheme.{0}ᵒᵖ).obj (Cat.of (Discrete PUnit))).toPseudoFunctor'

/-- Canonical structure-sheaf pullback on the nonempty constant stack. -/
private def unitStackModule : ModuleOnStackData singletonStack where
  module T := unitModule T.base
  transition f := (unitModulePullbackIso f.base).hom

/-- Zero transition maps on the same family of structure sheaves. -/
private def zeroTransitionStackModule : ModuleOnStackData singletonStack where
  module T := unitModule T.base
  transition _ := 0

/-- Structure sheaves on all test schemes are quasi-coherent. -/
theorem unitStackModule_isQuasiCoherent : unitStackModule.IsQuasiCoherent :=
  fun T => unitModule_isQuasiCoherent T.base

/-- The canonical unit pullback comparisons are genuine isomorphisms. -/
theorem unitStackModule_isCartesian : unitStackModule.IsCartesian := by
  intro T T' f
  change IsIso (unitModulePullbackIso f.base).hom
  infer_instance

/-- Canonical unit pullback satisfies identity and composition coherence. -/
theorem unitStackModule_isCoherent : unitStackModule.IsCoherent := by
  constructor
  · intro T
    exact unitModulePullbackIso_id T.base
  · intro T₀ T₁ T₂ f g
    change (unitModulePullbackIso (f.base ≫ g.base)).hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (unitModule T₂.base) ≫
        (Scheme.Modules.pullback f.base).map (unitModulePullbackIso g.base).hom ≫
          (unitModulePullbackIso f.base).hom
    rw [unitModulePullbackIso_comp g.base f.base]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- The chosen test object has nonempty affine base `Spec ℤ`. -/
private def integerStackObject : Pseudofunctor.CoGrothendieck singletonStack :=
  ⟨Spec (CommRingCat.of ℤ), ⟨PUnit.unit⟩⟩

/-- Detect the nonzero structure sheaf by its global unit section. -/
private theorem integerUnit_id_ne_zero :
    (𝟙 (unitModule integerStackObject.base)) ≠ 0 := by
  intro h
  have value := congrArg
    (fun f : unitModule integerStackObject.base ⟶ unitModule integerStackObject.base =>
      f.val.app (op (⊤ : integerStackObject.base.Opens))
        (1 : Γ(integerStackObject.base, ⊤))) h
  change (1 : Γ(Spec (CommRingCat.of ℤ), ⊤)) = 0 at value
  have integerValue := congrArg (fun r => (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom r) value
  exact (by decide : (1 : ℤ) ≠ 0) (by simpa only [map_one, map_zero] using integerValue)

/-- Zero transitions fail the identity coherence equation on a nonzero sheaf. -/
theorem zeroTransitionStackModule_not_isCoherent :
    ¬ zeroTransitionStackModule.IsCoherent := by
  intro h
  have eq_zero := (h.1 integerStackObject).symm
  change (Scheme.Modules.pullbackId integerStackObject.base).hom.app
    (unitModule integerStackObject.base) = 0 at eq_zero
  have id_zero : 𝟙 (unitModule integerStackObject.base) = 0 := by
    calc
      _ = (Scheme.Modules.pullbackId integerStackObject.base).inv.app
          (unitModule integerStackObject.base) ≫
            (Scheme.Modules.pullbackId integerStackObject.base).hom.app
              (unitModule integerStackObject.base) :=
        (Iso.inv_hom_id_app (Scheme.Modules.pullbackId integerStackObject.base) _).symm
      _ = 0 := by rw [eq_zero, Limits.comp_zero]
  exact integerUnit_id_ne_zero id_zero

/-- Zero transitions fail Cartesianity on the same nonzero sheaf. -/
theorem zeroTransitionStackModule_not_isCartesian :
    ¬ zeroTransitionStackModule.IsCartesian := by
  intro h
  letI : IsIso (0 : (Scheme.Modules.pullback (𝟙 integerStackObject.base)).obj
      (unitModule integerStackObject.base) ⟶ unitModule integerStackObject.base) :=
    h (𝟙 integerStackObject)
  apply integerUnit_id_ne_zero
  exact (cancel_epi (0 : (Scheme.Modules.pullback (𝟙 integerStackObject.base)).obj
      (unitModule integerStackObject.base) ⟶ unitModule integerStackObject.base)).mp (by simp)

/-- The split carrier has actual locally constant sections on the slice site. -/
private def integerSplitCarrier : FppfSetCarrier (Spec (CommRingCat.of ℤ)) :=
  ⟨splitSetPresheaf _ PUnit, splitSetPresheaf_isSheaf _ _⟩

/-- The nonempty constant singleton carrier splits already on the identity cover. -/
theorem integerSplitCarrier_isLocallySplit : integerSplitCarrier.IsLocallySplit := by
  let cover : FppfCover.{0,0} (Spec (CommRingCat.of ℤ)) :=
    Scheme.Cover.mkOfCovers PUnit (fun _ => Spec (CommRingCat.of ℤ))
      (fun _ => 𝟙 _) (fun x => ⟨PUnit.unit, x, rfl⟩)
      (fun _ => ⟨inferInstance, inferInstance⟩)
  refine ⟨cover, ?_⟩
  intro i
  refine ⟨PUnit, ⟨?_⟩⟩
  exact (sheafToPresheaf _ _).mapIso
    ((fppfTopology.overMapPullbackId (Type 0) _).app integerSplitCarrier)

/-- Independent module data place the rational skyscraper on the integer
base and structure sheaves elsewhere; every transition is specified as zero. -/
private def skyscraperStackModule : ModuleOnStackData singletonStack where
  module T := if h : T.base = Spec (CommRingCat.of ℤ) then
    h.symm ▸ algebraUnderlyingModule RelativeSpecExamples.skyscraperAlgebraAtTwo
    else unitModule T.base
  transition _ := 0

/-- The actual rational skyscraper at `(2)` witnesses failure of the
stack-module quasi-coherence predicate on a nonempty test scheme. -/
theorem skyscraperStackModule_not_isQuasiCoherent :
    ¬ skyscraperStackModule.IsQuasiCoherent := by
  intro h
  have qc := h integerStackObject
  change IsQuasiCoherentModule
    (if h : integerStackObject.base = Spec (CommRingCat.of ℤ) then
      h.symm ▸ algebraUnderlyingModule RelativeSpecExamples.skyscraperAlgebraAtTwo
      else unitModule integerStackObject.base) at qc
  simp only [integerStackObject, ↓reduceDIte] at qc
  exact RelativeSpecExamples.skyscraperAlgebraAtTwo_not_localization
    (sheafAlgebra_localizes _ qc (isAffineOpen_top (Spec (CommRingCat.of ℤ)))
      (2 : Γ(Spec (CommRingCat.of ℤ), ⊤)))

/-- The closed arithmetic fibre supplies a genuinely varying set carrier. -/
private abbrev binaryScheme := Spec (CommRingCat.of (ZMod 2))

/-- The closed fibre morphism retains its actual integer coefficient map. -/
private def binaryToInteger : binaryScheme ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- No nonempty fppf test scheme over the integers factors through characteristic two.
The image is open and contains the generic point, whose ideal does not contain two. -/
private theorem fppf_not_factor_binary {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of ℤ)) [Flat f] [LocallyOfFinitePresentation f]
    (g : Y ⟶ binaryScheme) (factor : g ≫ binaryToInteger = f) (y : Y) : False := by
  let η : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  have specializes : η ⤳ f y :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (show η.asIdeal ≤ (f y).asIdeal from bot_le)
  have image_open : IsOpen (Set.range f) := by
    simpa only [Set.image_univ] using f.isOpenMap Set.univ isOpen_univ
  obtain ⟨z, hz⟩ := specializes.mem_open image_open (show f y ∈ Set.range f from ⟨y, rfl⟩)
  have two_mem : (2 : ℤ) ∈ (f z).asIdeal := by
    rw [← factor]
    change (Int.castRingHom (ZMod 2)) 2 ∈ (g z).asIdeal
    change (2 : ZMod 2) ∈ (g z).asIdeal
    rw [show (2 : ZMod 2) = 0 by decide]
    exact Ideal.zero_mem _
  rw [hz] at two_mem
  exact (by decide : (2 : ℤ) ≠ 0) two_mem

/-- The characteristic-two representable sheaf restricted to integer test schemes. -/
private def binaryFibreCarrier : FppfSetCarrier (Spec (CommRingCat.of ℤ)) :=
  (fppfTopology.overPullback (Type 0) (Spec (CommRingCat.of ℤ))).obj
    ((GrothendieckTopology.yoneda fppfTopology).obj binaryScheme)

/-- The characteristic-two fibre cannot become a constant sheaf on an fppf cover.
A label produced on the nonempty fibre product would give a section of the
whole covering component, contradicting its open image in `Spec ℤ`. -/
theorem binaryFibreCarrier_not_isLocallySplit : ¬ binaryFibreCarrier.IsLocallySplit := by
  rintro ⟨cover, split⟩
  let x : binaryScheme := Classical.choice inferInstance
  obtain ⟨i, y, hy⟩ := cover.exists_eq (binaryToInteger x)
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
  obtain ⟨A, ⟨e⟩⟩ := split i
  let W : Over (cover.X i) := Over.mk (Limits.pullback.fst (cover.f i) binaryToInteger)
  let sectionOverFibre :
      (((fppfTopology.overMapPullback (Type 0) (cover.f i)).obj binaryFibreCarrier).val).obj
        (op W) :=
    Limits.pullback.snd (cover.f i) binaryToInteger
  let label : LocallyConstant ↑(Limits.pullback (cover.f i) binaryToInteger) A :=
    e.hom.app (op W) sectionOverFibre
  let a : A := label w
  let sectionOverChart := e.inv.app (op (Over.mk (𝟙 (cover.X i))))
    (LocallyConstant.const (cover.X i) a)
  letI : Flat (cover.f i) := (cover.map_prop i).1
  letI : LocallyOfFinitePresentation (cover.f i) := (cover.map_prop i).2
  exact fppf_not_factor_binary (cover.f i) sectionOverChart
    (specZIsTerminal.hom_ext _ _) y

/-- Two labels make distinct primitive operations and admissible tuples visible. -/
private def booleanCarriers : AffineCarriers ℤ PUnit PUnit where
  moduleCarrier _ := integerPrimitiveModule
  setCarrier _ := Bool

/-- A single genuine unary set operation, prior to any Law syntax. -/
private def unarySetSignature : PrimitiveSetSignature PUnit where
  Symbol := PUnit
  arity _ := 1
  input _ _ := PUnit.unit
  output _ := PUnit.unit

/-- Constant false and true are different interpretations of the same declaration. -/
private def constantBooleanOperation (b : Bool) :
    PrimitiveSetInterpretation booleanCarriers unarySetSignature where
  map _ _ := b

/-- The identity free-set comparison fixes each actual tuple generator. -/
private theorem identity_onSetTuple_single {ι : Type*} [Fintype ι]
    (j : ι → PUnit) (x : ∀ i, booleanCarriers.setCarrier (j i)) :
    (CarrierIso.refl booleanCarriers).onSetTuple j (Finsupp.single x 1) =
      Finsupp.single x 1 := by
  simpa only [one_smul] using
    (CarrierIso.refl booleanCarriers).onSetTuple_local j
      (u := (1 : ℤ)) (by simp [IsIdempotentElem]) x x (fun _ => rfl)

/-- Identity comparisons preserve the nonempty unary set declaration. -/
theorem identityCarrier_preservesSetOperations :
    (CarrierIso.refl booleanCarriers).PreservesSetOperations
      (constantBooleanOperation false) (constantBooleanOperation false) := by
  intro o γ
  rw [identity_onSetTuple_single]
  simp only [CarrierIso.refl, LinearEquiv.refl_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Even a copying-preserving identity cannot identify false and true primitives. -/
theorem identityCarrier_not_preservesSetOperations :
    ¬ (CarrierIso.refl booleanCarriers).PreservesSetOperations
      (constantBooleanOperation false) (constantBooleanOperation true) := by
  intro h
  have e := h PUnit.unit (fun _ => false)
  rw [identity_onSetTuple_single] at e
  have coefficient := congrArg (fun v => v false) e
  norm_num [constantBooleanOperation, CarrierIso.refl, Finsupp.single_apply] at coefficient
  exact Bool.false_ne_true coefficient.symm

/-- A nonempty unary tuple relation selects one of the two actual labels. -/
private def allowedBooleanTuple (b : Bool) :
    Set (∀ _ : Fin 1, Bool) := {fun _ => b}

/-- Identity comparisons preserve a specified nonempty admissible tuple relation. -/
theorem identityCarrier_preservesAllowedTuples :
    (CarrierIso.refl booleanCarriers).PreservesAllowedTuples
      (fun _ : Fin 1 => PUnit.unit) (allowedBooleanTuple false) (allowedBooleanTuple false) := by
  change (Submodule.span ℤ _).map _ = Submodule.span ℤ _
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨w, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, identity_onSetTuple_single _ γ⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨Finsupp.single γ 1, ⟨γ, hγ, rfl⟩, identity_onSetTuple_single _ γ⟩

/-- Two different nonempty relations on the same labels fail preservation. -/
theorem identityCarrier_not_preservesAllowedTuples :
    ¬ (CarrierIso.refl booleanCarriers).PreservesAllowedTuples
      (fun _ : Fin 1 => PUnit.unit) (allowedBooleanTuple false) (allowedBooleanTuple true) := by
  intro h
  let γ : Fin 1 → Bool := fun _ => false
  have hγ : γ ∈ allowedBooleanTuple false := rfl
  have mem_source : Finsupp.single γ (1 : ℤ) ∈
      admissibleTupleModule (R := ℤ) (fun _ : Fin 1 => Bool) (allowedBooleanTuple false) :=
    Submodule.subset_span ⟨γ, hγ, rfl⟩
  have relation_map :
      (admissibleTupleModule (R := ℤ) (fun _ : Fin 1 => Bool)
        (allowedBooleanTuple false)).map
          ((CarrierIso.refl booleanCarriers).onSetTuple (fun _ : Fin 1 => PUnit.unit)).toLinearMap =
      admissibleTupleModule (R := ℤ) (fun _ : Fin 1 => Bool) (allowedBooleanTuple true) := h
  have mem_target : Finsupp.single γ (1 : ℤ) ∈
      admissibleTupleModule (R := ℤ) (fun _ : Fin 1 => Bool) (allowedBooleanTuple true) := by
    rw [← relation_map]
    exact ⟨Finsupp.single γ 1, mem_source, identity_onSetTuple_single _ γ⟩
  have not_allowed : γ ∉ allowedBooleanTuple true := by
    intro e
    have value := congrFun e (0 : Fin 1)
    exact Bool.false_ne_true value
  have zero := admissibleTupleModule_coeff_eq_zero (R := ℤ)
    (fun _ : Fin 1 => Bool) (allowedBooleanTuple true) mem_target γ not_allowed
  norm_num at zero

end

end SHIGURE.StackQuantities.Examples
