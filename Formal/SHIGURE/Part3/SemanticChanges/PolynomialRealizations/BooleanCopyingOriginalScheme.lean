import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BooleanCopyingBaseIso
import Formal.SHIGURE.Part2.Recovery.CopyingRepresentations

/-! # The actual original-ring copying counterexample

In every universe the original product has its whole-ring lifted presentation,
with an actual scheme isomorphism and actual coefficient-changed native triple.
In universe zero the coefficient scheme is literally Spec(ℕ → ZMod 2), and
the endpoint carriers are literally ℕ and Bool. Relabeling is an actual mixed
comparison; actual represented scheme fibers retain the original image sizes.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying

/-- An equivalence of original labels gives an actual isomorphism of their constant carrier sheaves. -/
def constantLabelIso {S : Scheme.{u}} {X Y : Type u} (a : X ≃ Y) :
    constantCarrier S X ≅ constantCarrier S Y where
  hom := constantCarrierMap S a
  inv := constantCarrierMap S a.symm
  hom_inv_id := by
    ext T xs
    apply LocallyConstant.ext
    intro t
    change a.symm (a ((show LocallyConstant T.unop.left X from xs) t)) = _
    exact a.symm_apply_apply _
  inv_hom_id := by
    ext T xs
    apply LocallyConstant.ext
    intro t
    change a (a.symm ((show LocallyConstant T.unop.left Y from xs) t)) = _
    exact a.apply_symm_apply _

/-- Any actual carrier-sheaf isomorphism gives an actual isomorphism of these empty-primitive endpoint models. -/
def noOpsEndpointIso {S : Scheme.{u}} {X Y : Type u}
    (a : constantCarrier S X ≅ constantCarrier S Y) :
    noOpsEndpoint S X ≅ noOpsEndpoint S Y where
  hom := ObjectProperty.homMk {
    onSort := fun _ => a.hom
    preservesTotal := fun f => PEmpty.elim f
    preservesRelation := fun r => PEmpty.elim r
    preservesDomain := fun p => PEmpty.elim p
    preservesPartial := fun p => PEmpty.elim p
    preservesQuantity := fun q => PEmpty.elim q }
  inv := ObjectProperty.homMk {
    onSort := fun _ => a.inv
    preservesTotal := fun f => PEmpty.elim f
    preservesRelation := fun r => PEmpty.elim r
    preservesDomain := fun p => PEmpty.elim p
    preservesPartial := fun p => PEmpty.elim p
    preservesQuantity := fun q => PEmpty.elim q }
  hom_inv_id := ObjectProperty.hom_ext _ (SheafStructure.Hom.ext (funext (fun _ => a.hom_inv_id)))
  inv_hom_id := ObjectProperty.hom_ext _ (SheafStructure.Hom.ext (funext (fun _ => a.inv_hom_id)))

/-- Relabeling the whole original sheaf arrow retains the actual arrow between the independently relabeled endpoints. -/
def relabelSheafMap {S : Scheme.{u}} {X Y X' Y' : Type u}
    (h : constantCarrier S X ⟶ constantCarrier S Y)
    (a : constantCarrier S X ≅ constantCarrier S X')
    (b : constantCarrier S Y ≅ constantCarrier S Y') :
    constantCarrier S X' ⟶ constantCarrier S Y' := a.inv ≫ h ≫ b.hom

/-- Relabeling is an actual original mixed comparison, with its whole actual sheaf square. -/
def relabelTripleComparison {S : Scheme.{u}} {X Y X' Y' : Type u}
    (h : constantCarrier S X ⟶ constantCarrier S Y)
    (a : constantCarrier S X ≅ constantCarrier S X')
    (b : constantCarrier S Y ≅ constantCarrier S Y') :
    CopyingTheory.PrimitiveComparison (noOpsTriple h) (noOpsTriple (relabelSheafMap h a b)) where
  sourceIso := noOpsEndpointIso a
  targetIso := noOpsEndpointIso b
  comm s := by
    change a.hom ≫
        (show constantCarrier S X' ⟶ constantCarrier S Y' from
          (noOpsTriple (relabelSheafMap h a b)).comparison.val s) =
      (show constantCarrier S X ⟶ constantCarrier S Y from (noOpsTriple h).comparison.val s) ≫ b.hom
    have left := congrArg (fun k : constantCarrier S X' ⟶ constantCarrier S Y' => a.hom ≫ k)
      (noOpsTriple_rawMap (relabelSheafMap h a b) s)
    have right := congrArg (fun k : constantCarrier S X ⟶ constantCarrier S Y => k ≫ b.hom)
      (noOpsTriple_rawMap h s)
    have middle : a.hom ≫ relabelSheafMap h a b = h ≫ b.hom := by
      change a.hom ≫ a.inv ≫ h ≫ b.hom = h ≫ b.hom
      exact a.hom_inv_id_assoc _
    exact left.trans (middle.trans right.symm)

/-- Reading the actual scheme representation of a constant-carrier arrow recovers the entire original sheaf arrow. -/
theorem constantSchemeSheafMap_readMap {S : Scheme.{u}} {X Y : Type u}
    (h : constantCarrier S X ⟶ constantCarrier S Y) :
    constantSchemeSheafMap ((RelativeRepresentation.constant S X).readMap
      (RelativeRepresentation.constant S Y) h) = h := by
  have points := (RelativeRepresentation.constant S X).readMap_points
    (RelativeRepresentation.constant S Y) h
  unfold constantSchemeSheafMap
  rw [points]
  simp only [RelativeRepresentation.constant, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual generated special point on the whole-ring lifted presentation of the original spectrum. -/
def liftedOriginalSpecialPoint : LiftedOriginalBase.{u} :=
  liftedOriginalBaseIso.inv (specialPrime BooleanField)

/-- The actual original-ring native triple in any chosen universe. -/
def liftedOriginalTriple :
    CopyingTheory.PrimitiveChange (B₀ := LiftedOriginalBase.{u}) (Interpretation.identity noOpsTheory) :=
  booleanTripleOver liftedOriginalBaseIso.hom

/-- The actual native copying categories are isomorphic, with the original coefficient-restriction functor. -/
def liftedOriginalNativeCategoryIso :
    (copyingCoefficients noOpsTheory).obj (op BooleanBase.{u}) ≅
      (copyingCoefficients noOpsTheory).obj (op LiftedOriginalBase.{u}) :=
  copyingModelsIsoOfBaseIso liftedOriginalBaseIso.{u}

/-- The actual scheme-theoretic fiber image over the generated original-base point is one point. -/
theorem liftedOriginal_special_actualFiber_image_one :
    Nat.card (Set.range (fun z :
      (constantSchemeOver LiftedOriginalBase.{u} (ULift.{u} ℕ)).hom.fiber liftedOriginalSpecialPoint =>
        schemeFiberMap (booleanSchemeMapOver liftedOriginalBaseIso.hom) liftedOriginalSpecialPoint z)) = 1 := by
  calc
    _ = Nat.card (BooleanFiberImage (liftedOriginalBaseIso.hom liftedOriginalSpecialPoint)) :=
      Nat.card_congr (baseChangedFiberImageEquiv liftedOriginalBaseIso.hom liftedOriginalSpecialPoint)
    _ = 1 := by
      change booleanFiberImageCard (liftedOriginalBaseIso.hom
        (liftedOriginalBaseIso.inv (specialPrime BooleanField.{u}))) = 1
      rw [baseIso_hom_inv_apply]
      exact specialPrime_fiberImage_card

/-- Every lifted-original open neighborhood contains a two-image actual scheme-theoretic fiber. -/
theorem liftedOriginal_every_open_neighborhood_two_image_fiber
    (U : LiftedOriginalBase.{u}.Opens) (hp : liftedOriginalSpecialPoint ∈ U) :
    ∃ q ∈ U, Nat.card (Set.range (fun z :
      (constantSchemeOver LiftedOriginalBase.{u} (ULift.{u} ℕ)).hom.fiber q =>
        schemeFiberMap (booleanSchemeMapOver liftedOriginalBaseIso.hom) q z)) = 2 := by
  obtain ⟨m, hm⟩ := baseIso_neighborhood_coordinate liftedOriginalBaseIso U hp
  refine ⟨liftedOriginalBaseIso.inv (coordinatePrime BooleanField m), hm, ?_⟩
  calc
    _ = Nat.card (BooleanFiberImage (liftedOriginalBaseIso.hom
        (liftedOriginalBaseIso.inv (coordinatePrime BooleanField m)))) :=
      Nat.card_congr (baseChangedFiberImageEquiv liftedOriginalBaseIso.hom _)
    _ = 2 := by
      rw [baseIso_hom_inv_apply]
      exact coordinatePrime_fiberImage_card m

/-- Every actual original-base open neighborhood retains nonisomorphism to all native constant functions in that universe. -/
theorem liftedOriginal_no_constant_triple
    (U : LiftedOriginalBase.{u}.Opens) (hp : liftedOriginalSpecialPoint ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty (CopyingTheory.PrimitiveComparison (booleanTripleOverOnOpen liftedOriginalBaseIso.hom U)
      (constantPrimitiveTriple U.toScheme f)) :=
  no_constant_triple_over_baseIso liftedOriginalBaseIso U hp X Y f

/-- The actual original-base comma isomorphisms are excluded for all original open neighborhoods and native comparators. -/
theorem liftedOriginal_no_constant_commaIso
    (U : LiftedOriginalBase.{u}.Opens) (hp : liftedOriginalSpecialPoint ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((booleanTripleOverOnOpen liftedOriginalBaseIso.hom U).toComma ≅
      (constantPrimitiveTriple U.toScheme f).toComma) :=
  no_constant_commaIso_over_baseIso liftedOriginalBaseIso U hp X Y f

/-- The same actual lifted-original open excludes every original comparison-core arrow. -/
theorem liftedOriginal_no_constant_coreHom
    (U : LiftedOriginalBase.{u}.Opens) (hp : liftedOriginalSpecialPoint ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((booleanTripleOverOnOpen liftedOriginalBaseIso.hom U).toCore ⟶
      (constantPrimitiveTriple U.toScheme f).toCore) :=
  no_constant_coreHom_over_baseIso liftedOriginalBaseIso U hp X Y f

/-- The coefficient scheme here is literally the spectrum of the original product ring. -/
abbrev OriginalBase : Scheme.{0} := Spec (CommRingCat.of (ℕ → ZMod 2))

/-- The generated special point of the actual literal original coefficient scheme. -/
def originalSpecialPoint : OriginalBase :=
  literalOriginalBaseIso.inv (specialPrime BooleanField.{0})

/-- The actual scheme-isomorphism point is precisely the previously generated literal maximal ideal. -/
theorem originalSpecialPoint_eq_literalSpecialPrime :
    originalSpecialPoint = literalSpecialPrime.{0} := rfl

/-- The actual original coefficient point is maximal by the generated proper finite-support ideal. -/
theorem originalSpecialPoint_isMaximal : originalSpecialPoint.asIdeal.IsMaximal := by
  rw [originalSpecialPoint_eq_literalSpecialPrime]
  exact literalSpecialPrime_isMaximal

/-- The literal finite-support ideal is contained in the actual original coefficient point. -/
theorem finiteSupportIdeal_le_originalSpecialPoint :
    finiteSupportIdeal (ZMod 2) ≤ originalSpecialPoint.asIdeal := by
  rw [originalSpecialPoint_eq_literalSpecialPrime]
  exact finiteSupportIdeal_le_literalSpecialPrime

/-- The whole native model category over the literal original ring is the actual coefficient-changed native category. -/
def originalNativeCategoryIso :
    (copyingCoefficients noOpsTheory).obj (op BooleanBase.{0}) ≅
      (copyingCoefficients noOpsTheory).obj (op OriginalBase) :=
  copyingModelsIsoOfBaseIso literalOriginalBaseIso

/-- The actual original sheaf arrow has literally the natural-number and Boolean endpoint carriers. -/
def originalSheafMap : constantCarrier OriginalBase ℕ ⟶ constantCarrier OriginalBase Bool :=
  relabelSheafMap (booleanSheafMapOver literalOriginalBaseIso.hom)
    (constantLabelIso naturalLabelsEquiv.{0}) (constantLabelIso booleanLabelsEquiv.{0})

/-- The actual original native mixed triple has the literal original endpoint carriers. -/
def originalTriple :
    CopyingTheory.PrimitiveChange (B₀ := OriginalBase) (Interpretation.identity noOpsTheory) :=
  noOpsTriple originalSheafMap

/-- The actual base-changed original triple and its literal-label presentation are isomorphic in the original mixed category. -/
def originalTripleComparison :
    CopyingTheory.PrimitiveComparison (booleanTripleOver literalOriginalBaseIso.hom) originalTriple :=
  relabelTripleComparison (booleanSheafMapOver literalOriginalBaseIso.hom)
    (constantLabelIso naturalLabelsEquiv.{0}) (constantLabelIso booleanLabelsEquiv.{0})

/-- The actual relative scheme representing the original natural-to-Boolean sheaf arrow. -/
def originalSchemeMap : constantSchemeOver OriginalBase ℕ ⟶ constantSchemeOver OriginalBase Bool :=
  (RelativeRepresentation.constant OriginalBase ℕ).readMap
    (RelativeRepresentation.constant OriginalBase Bool) originalSheafMap

/-- The original actual scheme representation recovers the entire actual sheaf map. -/
theorem originalSchemeMap_sheaf : constantSchemeSheafMap originalSchemeMap = originalSheafMap :=
  constantSchemeSheafMap_readMap originalSheafMap

/-- The actual literal-original scheme fiber image is equivalent to the original proved Boolean-product fiber image. -/
def originalFiberImageEquiv (p : OriginalBase) :
    Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber p =>
      schemeFiberMap originalSchemeMap p z) ≃ BooleanFiberImage (literalOriginalBaseIso.hom p) :=
  (schemeFiberImageEquivResidue originalSchemeMap p).trans
    ((Equiv.setCongr (congrArg (fun h : constantCarrier OriginalBase ℕ ⟶ constantCarrier OriginalBase Bool =>
      Set.range (residueValue h p)) originalSchemeMap_sheaf)).trans
      ((primitiveComparisonRangeEquiv originalTripleComparison p).symm.trans
        ((Equiv.setCongr (congrArg Set.range
          (funext (residueValue_changeConstantMapBase literalOriginalBaseIso.hom
            booleanProductSchemeMap p)))).trans
          (schemeFiberImageEquivResidue booleanProductSchemeMap (literalOriginalBaseIso.hom p)).symm)))

/-- Every literal-original actual scheme fiber image is finite through its whole original fiber-image equivalence. -/
instance originalFiberImageFinite (p : OriginalBase) :
    Finite (Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber p =>
      schemeFiberMap originalSchemeMap p z)) :=
  Finite.of_equiv (BooleanFiberImage (literalOriginalBaseIso.hom p)) (originalFiberImageEquiv p).symm

/-- The actual original natural-to-Boolean scheme fiber image has one point at the generated maximal ideal. -/
theorem original_special_fiber_image_one :
    Nat.card (Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber originalSpecialPoint =>
      schemeFiberMap originalSchemeMap originalSpecialPoint z)) = 1 := by
  calc
    _ = Nat.card (BooleanFiberImage (literalOriginalBaseIso.hom originalSpecialPoint)) :=
      Nat.card_congr (originalFiberImageEquiv originalSpecialPoint)
    _ = 1 := by
      change booleanFiberImageCard (literalOriginalBaseIso.hom
        (literalOriginalBaseIso.inv (specialPrime BooleanField.{0}))) = 1
      rw [baseIso_hom_inv_apply]
      exact specialPrime_fiberImage_card

/-- Every original open neighborhood contains a two-image fiber of the actual literal original scheme arrow. -/
theorem original_every_open_neighborhood_two_image_fiber
    (U : OriginalBase.Opens) (hp : originalSpecialPoint ∈ U) :
    ∃ q ∈ U, Nat.card (Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber q =>
      schemeFiberMap originalSchemeMap q z)) = 2 := by
  obtain ⟨m, hm⟩ := baseIso_neighborhood_coordinate literalOriginalBaseIso U hp
  refine ⟨literalOriginalBaseIso.inv (coordinatePrime BooleanField m), hm, ?_⟩
  calc
    _ = Nat.card (BooleanFiberImage (literalOriginalBaseIso.hom
        (literalOriginalBaseIso.inv (coordinatePrime BooleanField m)))) :=
      Nat.card_congr (originalFiberImageEquiv _)
    _ = 2 := by
      rw [baseIso_hom_inv_apply]
      exact coordinatePrime_fiberImage_card m

/-- Every literal original basic-open neighborhood has a two-image fiber of that same actual original scheme arrow. -/
theorem original_every_basic_neighborhood_two_image_fiber
    (r : ℕ → ZMod 2) (hp : originalSpecialPoint ∈ PrimeSpectrum.basicOpen r) :
    ∃ q : OriginalBase, q ∈ PrimeSpectrum.basicOpen r ∧
      Nat.card (Set.range (fun z : (constantSchemeOver OriginalBase ℕ).hom.fiber q =>
        schemeFiberMap originalSchemeMap q z)) = 2 :=
  original_every_open_neighborhood_two_image_fiber
    (show OriginalBase.Opens from PrimeSpectrum.basicOpen r) hp

/-- The actual original arrow on an open has the literal endpoints, relabeled through their actual sheaf isomorphisms. -/
def originalRestrictedSheafMap (U : OriginalBase.Opens) :
    constantCarrier U.toScheme ℕ ⟶ constantCarrier U.toScheme Bool :=
  relabelSheafMap (booleanSheafMapOverOnOpen literalOriginalBaseIso.hom U)
    (constantLabelIso naturalLabelsEquiv.{0}) (constantLabelIso booleanLabelsEquiv.{0})

/-- This original open arrow is the whole actual coefficient restriction of the original global arrow. -/
theorem originalRestrictedSheafMap_eq_restriction (U : OriginalBase.Opens) :
    originalRestrictedSheafMap U =
      (show constantCarrier U.toScheme ℕ ⟶ constantCarrier U.toScheme Bool from
        (Scheme.zariskiTopology.overMapPullback (Type 0) U.ι).map originalSheafMap) := by
  unfold originalRestrictedSheafMap originalSheafMap relabelSheafMap
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- The actual original mixed object restricted to the original open. -/
def originalRestrictedTriple (U : OriginalBase.Opens) :
    CopyingTheory.PrimitiveChange (B₀ := U.toScheme) (Interpretation.identity noOpsTheory) :=
  noOpsTriple (originalRestrictedSheafMap U)

/-- The actual original open triple is an original mixed comparison of the actual base-changed open triple. -/
def originalRestrictedTripleComparison (U : OriginalBase.Opens) :
    CopyingTheory.PrimitiveComparison (booleanTripleOverOnOpen literalOriginalBaseIso.hom U)
      (originalRestrictedTriple U) :=
  relabelTripleComparison (booleanSheafMapOverOnOpen literalOriginalBaseIso.hom U)
    (constantLabelIso naturalLabelsEquiv.{0}) (constantLabelIso booleanLabelsEquiv.{0})

/-- On the literal original spectrum no open neighborhood triple is comparable to any original native constant function. -/
theorem original_no_constant_triple
    (U : OriginalBase.Opens) (hp : originalSpecialPoint ∈ U)
    (X Y : Type) (f : X → Y) :
    IsEmpty (CopyingTheory.PrimitiveComparison (originalRestrictedTriple U)
      (constantPrimitiveTriple U.toScheme f)) := by
  refine ⟨fun C => ?_⟩
  exact (no_constant_commaIso_over_baseIso literalOriginalBaseIso U hp X Y f).false
    ((originalRestrictedTripleComparison U).toCommaIso ≪≫ C.toCommaIso)

/-- Every actual original comma-object isomorphism to a constant native triple is excluded on that same original open. -/
theorem original_no_constant_commaIso
    (U : OriginalBase.Opens) (hp : originalSpecialPoint ∈ U)
    (X Y : Type) (f : X → Y) :
    IsEmpty ((originalRestrictedTriple U).toComma ≅ (constantPrimitiveTriple U.toScheme f).toComma) := by
  refine ⟨fun i => ?_⟩
  exact (original_no_constant_triple U hp X Y f).false (CopyingTheory.PrimitiveComparison.ofCommaIso i)

/-- Every original comparison-core arrow to a native constant triple is excluded on the literal original open. -/
theorem original_no_constant_coreHom
    (U : OriginalBase.Opens) (hp : originalSpecialPoint ∈ U)
    (X Y : Type) (f : X → Y) :
    IsEmpty ((originalRestrictedTriple U).toCore ⟶ (constantPrimitiveTriple U.toScheme f).toCore) := by
  refine ⟨fun i => ?_⟩
  exact (original_no_constant_commaIso U hp X Y f).false i.iso

end SHIGURE.SemanticChanges.BooleanCopying
