import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BooleanCopyingLiteralReadout

/-! # Actual base isomorphisms and the original copying triple

Ring equivalences are sent through the actual contravariant scheme functor.
The original triple is then changed along that scheme morphism, retaining
the actual coefficient-restricted endpoint models and whole sheaf arrow.
Its actual scheme-theoretic fiber image and every open restriction are read
through the already proved residue comparison.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying

/-- A ring equivalence gives an actual scheme isomorphism with the contravariant orientation. -/
def schemeIsoOfRingEquiv {R T : Type u} [CommRing R] [CommRing T] (r : R ≃+* T) :
    Spec (CommRingCat.of T) ≅ Spec (CommRingCat.of R) :=
  Scheme.Spec.mapIso r.toCommRingCatIso.op

/-- The lifted original product and the coefficientwise lifted product are actual isomorphic rings in the same universe. -/
def liftedOriginalRingEquiv :
    BooleanProductRing.{u} ≃+* ULift.{u} (ℕ → ZMod 2) :=
  booleanProductRingEquiv.trans ULift.ringEquiv.symm

/-- The original product scheme presented in the chosen universe. -/
abbrev LiftedOriginalBase : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} (ℕ → ZMod 2)))

/-- The ring isomorphism is used to construct an actual scheme isomorphism, rather than only a map of points. -/
def liftedOriginalBaseIso : LiftedOriginalBase.{u} ≅ BooleanBase.{u} :=
  schemeIsoOfRingEquiv liftedOriginalRingEquiv

/-- In universe zero the source is the literal original spectrum itself. -/
def literalOriginalBaseIso :
    Spec (CommRingCat.of (ℕ → ZMod 2)) ≅ BooleanBase.{0} :=
  schemeIsoOfRingEquiv booleanProductRingEquiv.{0}

/-- The actual native copying model categories are isomorphic along an actual base scheme isomorphism. -/
def copyingModelsIsoOfBaseIso {S : Scheme.{u}} (e : S ≅ BooleanBase.{u}) :
    (copyingCoefficients noOpsTheory).obj (op BooleanBase.{u}) ≅
      (copyingCoefficients noOpsTheory).obj (op S) :=
  (copyingCoefficients noOpsTheory).mapIso e.op

/-- The forward native-category map is the original coefficient-restriction functor on every model and arrow. -/
theorem copyingModelsIsoOfBaseIso_hom {S : Scheme.{u}} (e : S ≅ BooleanBase.{u}) :
    (copyingModelsIsoOfBaseIso e).hom.toFunctor =
      restrictCopyingCoefficients noOpsTheory e.hom := rfl

/-- The actual scheme arrow obtained by changing the original Boolean copying map along a base morphism. -/
def booleanSchemeMapOver {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) :
    constantSchemeOver S (ULift.{u} ℕ) ⟶ constantSchemeOver S (ULift.{u} Bool) :=
  changeConstantMapBase b booleanProductSchemeMap

/-- The same changed actual scheme arrow gives the original actual sheaf map over the new base. -/
def booleanSheafMapOver {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) :
    constantCarrier S (ULift.{u} ℕ) ⟶ constantCarrier S (ULift.{u} Bool) :=
  constantSchemeSheafMap (booleanSchemeMapOver b)

/-- The whole changed sheaf arrow is the actual coefficient restriction of the original arrow. -/
theorem booleanSheafMapOver_eq_restriction {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) :
    booleanSheafMapOver b =
      (show constantCarrier S (ULift.{u} ℕ) ⟶ constantCarrier S (ULift.{u} Bool) from
        (Scheme.zariskiTopology.overMapPullback (Type u) b).map booleanProductSheafMap) :=
  (constantSchemeSheafMap_baseChange b booleanProductSchemeMap).symm

/-- The actual mixed triple over the changed coefficient scheme. -/
def booleanTripleOver {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) :
    CopyingTheory.PrimitiveChange (B₀ := S) (Interpretation.identity noOpsTheory) :=
  noOpsTriple (booleanSheafMapOver b)

/-- Its source is the actual coefficient restriction of the original independently supplied source model. -/
theorem booleanTripleOver_source {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) :
    (booleanTripleOver b).source =
      (restrictCopyingCoefficients noOpsTheory b).obj booleanProductTriple.source :=
  (noOpsEndpoint_baseChange b (ULift.{u} ℕ)).symm

/-- Its target is the actual coefficient restriction of the original independently supplied target model. -/
theorem booleanTripleOver_target {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) :
    (booleanTripleOver b).target =
      (restrictCopyingCoefficients noOpsTheory b).obj booleanProductTriple.target :=
  (noOpsEndpoint_baseChange b (ULift.{u} Bool)).symm

/-- The changed original triple retains its whole original actual sheaf map in the native comma Hom. -/
theorem booleanTripleOver_comma_onSort {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u})
    (s : noOpsSignature.{u}.SortType) :
    (show constantCarrier S (ULift.{u} ℕ) ⟶ constantCarrier S (ULift.{u} Bool) from
      (booleanTripleOver b).toComma.hom.hom.onSort s) = booleanSheafMapOver b :=
  noOpsTriple_comma_onSort (booleanSheafMapOver b) s

/-- The whole actual image of a changed scheme-theoretic fiber is the original actual image at its mapped base point. -/
def baseChangedFiberImageEquiv {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) (p : S) :
    Set.range (fun z : (constantSchemeOver S (ULift.{u} ℕ)).hom.fiber p =>
      schemeFiberMap (booleanSchemeMapOver b) p z) ≃ BooleanFiberImage (b p) :=
  (schemeFiberImageEquivResidue (booleanSchemeMapOver b) p).trans
    ((Equiv.setCongr (congrArg Set.range
      (funext (residueValue_changeConstantMapBase b booleanProductSchemeMap p)))).trans
        (schemeFiberImageEquivResidue booleanProductSchemeMap (b p)).symm)

/-- Restrict the whole actual changed arrow to an actual open subscheme. -/
def booleanSheafMapOverOnOpen {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) (U : S.Opens) :
    constantCarrier U.toScheme (ULift.{u} ℕ) ⟶ constantCarrier U.toScheme (ULift.{u} Bool) :=
  (Scheme.zariskiTopology.overMapPullback (Type u) U.ι).map (booleanSheafMapOver b)

/-- The actual mixed object on the new open is formed from the actual coefficient-restricted arrow. -/
def booleanTripleOverOnOpen {S : Scheme.{u}} (b : S ⟶ BooleanBase.{u}) (U : S.Opens) :
    CopyingTheory.PrimitiveChange (B₀ := U.toScheme) (Interpretation.identity noOpsTheory) :=
  noOpsTriple (booleanSheafMapOverOnOpen b U)

/-- Whole residue evaluation of the changed and then restricted arrow retains the original mapped base point. -/
theorem booleanSheafMapOverOnOpen_residue_fun {S : Scheme.{u}}
    (b : S ⟶ BooleanBase.{u}) (U : S.Opens) (p : U.toScheme) :
    residueValue (booleanSheafMapOverOnOpen b U) p =
      residueValue booleanProductSheafMap (b (U.ι p)) := by
  apply funext
  intro x
  have whole := congrArg
    (fun h : constantCarrier U.toScheme (ULift.{u} ℕ) ⟶
      constantCarrier U.toScheme (ULift.{u} Bool) => residueValue h p x)
    (constantSchemeSheafMap_baseChange U.ι (booleanSchemeMapOver b))
  exact whole.trans
    ((residueValue_changeConstantMapBase U.ι (booleanSchemeMapOver b) p x).trans
      (residueValue_changeConstantMapBase b booleanProductSchemeMap (U.ι p) x))

/-- An actual base isomorphism maps its inverse point back to the same original point. -/
theorem baseIso_hom_inv_apply {S : Scheme.{u}} (e : S ≅ BooleanBase.{u}) (p : BooleanBase.{u}) :
    e.hom (e.inv p) = p := by
  have h := congrArg (fun f : BooleanBase.{u} ⟶ BooleanBase.{u} => f p) e.inv_hom_id
  exact h

/-- Every actual open neighborhood on an isomorphic base contains the inverse of an original coordinate point. -/
theorem baseIso_neighborhood_coordinate {S : Scheme.{u}} (e : S ≅ BooleanBase.{u})
    (U : S.Opens) (hp : e.inv (specialPrime BooleanField) ∈ U) :
    ∃ m, e.inv (coordinatePrime BooleanField m) ∈ U := by
  let V : BooleanBase.{u}.Opens := ⟨e.inv ⁻¹' U, U.isOpen.preimage e.inv.continuous⟩
  obtain ⟨m, hm⟩ := every_open_neighborhood_has_coordinate V hp
  exact ⟨m, hm⟩

/-- On an actual isomorphic base, no original open-neighborhood triple is comparable to any native constant function. -/
theorem no_constant_triple_over_baseIso {S : Scheme.{u}} (e : S ≅ BooleanBase.{u})
    (U : S.Opens) (hp : e.inv (specialPrime BooleanField) ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty (CopyingTheory.PrimitiveComparison (booleanTripleOverOnOpen e.hom U)
      (constantPrimitiveTriple U.toScheme f)) := by
  refine ⟨fun C => ?_⟩
  let p : U.toScheme := ⟨e.inv (specialPrime BooleanField), hp⟩
  obtain ⟨m, hm⟩ := baseIso_neighborhood_coordinate e U hp
  let q : U.toScheme := ⟨e.inv (coordinatePrime BooleanField m), hm⟩
  have hpCard : Nat.card (Set.range (residueValue (booleanSheafMapOverOnOpen e.hom U) p)) = 1 := by
    rw [booleanSheafMapOverOnOpen_residue_fun]
    change Nat.card (Set.range (residueValue booleanProductSheafMap
      (e.hom (e.inv (specialPrime BooleanField))))) = 1
    rw [baseIso_hom_inv_apply]
    have actual := specialPrime_fiberImage_card.{u}
    rw [booleanFiberImageCard_eq_residueCard] at actual
    exact actual
  have hqCard : Nat.card (Set.range (residueValue (booleanSheafMapOverOnOpen e.hom U) q)) = 2 := by
    rw [booleanSheafMapOverOnOpen_residue_fun]
    change Nat.card (Set.range (residueValue booleanProductSheafMap
      (e.hom (e.inv (coordinatePrime BooleanField m))))) = 2
    rw [baseIso_hom_inv_apply]
    have actual := coordinatePrime_fiberImage_card.{u} m
    rw [booleanFiberImageCard_eq_residueCard] at actual
    exact actual
  have fromP := Nat.card_congr (comparisonNativeRangeEquiv (booleanSheafMapOverOnOpen e.hom U) f C p)
  have fromQ := Nat.card_congr (comparisonNativeRangeEquiv (booleanSheafMapOverOnOpen e.hom U) f C q)
  rw [hpCard] at fromP
  rw [hqCard] at fromQ
  exact (by decide : (1 : ℕ) ≠ 2) (fromP.trans fromQ.symm)

/-- The original actual comma isomorphisms are excluded on every such neighborhood of the actual changed base. -/
theorem no_constant_commaIso_over_baseIso {S : Scheme.{u}} (e : S ≅ BooleanBase.{u})
    (U : S.Opens) (hp : e.inv (specialPrime BooleanField) ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((booleanTripleOverOnOpen e.hom U).toComma ≅ (constantPrimitiveTriple U.toScheme f).toComma) := by
  refine ⟨fun i => ?_⟩
  exact (no_constant_triple_over_baseIso e U hp X Y f).false
    (CopyingTheory.PrimitiveComparison.ofCommaIso i)

/-- The original actual comparison-core arrows are excluded over the actual changed coefficient scheme. -/
theorem no_constant_coreHom_over_baseIso {S : Scheme.{u}} (e : S ≅ BooleanBase.{u})
    (U : S.Opens) (hp : e.inv (specialPrime BooleanField) ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((booleanTripleOverOnOpen e.hom U).toCore ⟶ (constantPrimitiveTriple U.toScheme f).toCore) := by
  refine ⟨fun i => ?_⟩
  exact (no_constant_commaIso_over_baseIso e U hp X Y f).false i.iso

end SHIGURE.SemanticChanges.BooleanCopying
