import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberConsumers
import Formal.SHIGURE.Part2.Families.SchemeLawLocality
import Mathlib.Logic.Function.Basic

/-!
# Concrete named tensor reducts along data isomorphisms

The shared sort modules are replaced by the specified target modules. Every
primitive is conjugated along the actual carrier comparison, and the existing
native isomorphism transports all written Laws. The returned reduct equality
and its whole comparison are generated from the original data isomorphism.

## Implementation notes

Replace exactly the named carriers by the specified target modules and conjugate primitives
using the given shared isomorphism and identity at the other carriers. This realizes the
strict fixed datum. Keeping every original carrier would give a model only isomorphic to the
required reduct.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
open CategoryTheory TensorRealization

section CarrierConjugation
variable {R : Type u} [CommRing R] {S : Signature.{u}}

/-- Conjugate each actual multilinear primitive to the specified modules. -/
private def conjugateStructure (A : TensorStructure R S)
    (M : S.SortType → ModuleCat.{u} R) (e : ∀ s, A.carrier s ≃ₗ[R] M s) :
    TensorStructure R S where
  carrier := M
  total op := (e _).toLinearMap.compMultilinearMap
    ((A.total op).compLinearMap (fun i => (e i.1).symm.toLinearMap))
  quantity q := (e _).toLinearMap.compMultilinearMap
    ((A.quantity q).compLinearMap (fun i => (e i.1).symm.toLinearMap))

/-- The given carrier equivalences preserve the conjugated primitives. -/
private def conjugateHom (A : TensorStructure R S)
    (M : S.SortType → ModuleCat.{u} R) (e : ∀ s, A.carrier s ≃ₗ[R] M s) :
    A ⟶ conjugateStructure A M e where
  onSort s := (e s).toLinearMap
  preservesTotal op xs := by
    change e _ (A.total op xs) =
      e _ (A.total op (fun i => (e i.1).symm (e i.1 (xs i))))
    simp only [LinearEquiv.symm_apply_apply]
  preservesQuantity q xs := by
    change e _ (A.quantity q xs) =
      e _ (A.quantity q (fun i => (e i.1).symm (e i.1 (xs i))))
    simp only [LinearEquiv.symm_apply_apply]

/-- The existing native constructor supplies the preserving inverse. -/
private def conjugateIso (A : TensorStructure R S)
    (M : S.SortType → ModuleCat.{u} R) (e : ∀ s, A.carrier s ≃ₗ[R] M s) :
    A ≅ conjugateStructure A M e :=
  structureIsoOfCarrierEquiv (conjugateHom A M e) e (fun _ => rfl)

/-- A native iso whose sort maps are the carrier equality casts determines
an equality of the entire structure, including all primitive operations. -/
private theorem structure_eq_of_carrier_identity
    {A B : TensorStructure R S} (hc : A.carrier = B.carrier) (e : A ≅ B)
    (he : ∀ s, e.hom.onSort s = (eqToHom (congrFun hc s)).hom) : A = B := by
  cases A with
  | mk M total quantity =>
    cases B with
    | mk N total' quantity' =>
      cases hc
      have ht : total = total' := by
        funext op
        apply MultilinearMap.ext
        intro xs
        have square := e.hom.preservesTotal op xs
        simpa only [he, eqToHom_refl] using square
      have hq : quantity = quantity' := by
        funext q
        apply MultilinearMap.ext
        intro xs
        have square := e.hom.preservesQuantity q xs
        simpa only [he, eqToHom_refl] using square
      cases ht
      cases hq
      rfl

/-- The same native iso is exactly the equality iso of the generated whole
structure equality; no new comparison or carrier condition is supplied. -/
private theorem iso_eq_generated_eqToIso
    {A B : TensorStructure R S} (hc : A.carrier = B.carrier) (e : A ≅ B)
    (he : ∀ s, e.hom.onSort s = (eqToHom (congrFun hc s)).hom) :
    e = eqToIso (structure_eq_of_carrier_identity hc e he) := by
  cases structure_eq_of_carrier_identity hc e he
  have hcRefl : hc = rfl := Subsingleton.elim _ _
  cases hcRefl
  apply Iso.ext
  apply TensorStructure.Hom.ext
  funext s
  exact he s

/-- A dependent family of module isos respects equality of its index,
with every carrier cast made explicit before any named model is supplied. -/
private theorem moduleIso_reindex_cast
    {I J : Type u} (f : J → I) (M : I → ModuleCat.{u} R)
    (N : J → ModuleCat.{u} R) (isos : ∀ j, M (f j) ≅ N j)
    {a b : J} (h : a = b) (hs : f a = f b)
    {Q : ModuleCat.{u} R} (ha : Q = N a) (hb : Q = N b) :
    eqToIso (congrArg M hs.symm) ≪≫ isos a ≪≫ (eqToIso ha).symm ≪≫ eqToIso hb =
      isos b := by
  cases h
  have hsRefl : hs = rfl := Subsingleton.elim _ _
  cases hsRefl
  have hsame : hb = ha := Subsingleton.elim _ _
  cases hsame
  simp only [eqToIso_refl, Iso.refl_trans, Iso.symm_self_id, Iso.trans_refl]

end CarrierConjugation

section NamedCarriers
variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}
  (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
  (A : Models P R) (E : TensorStructure R K)
  (e : (fixedReduct (P := P) names R).obj A ≅ E)

/-- Replace only the actual shared-sort image; all other modules remain original. -/
private def targetCarrier : P.signature.SortType → ModuleCat.{u} R :=
  Function.extend names.val.onSort E.carrier A.obj.carrier

/-- Injectivity of the original named inclusion gives exactly the requested
module at every shared sort, also for an empty shared signature. -/
private theorem targetCarrier_named (s : K.SortType) :
    targetCarrier names R A E (names.val.onSort s) = E.carrier s :=
  names.property.1.extend_apply E.carrier A.obj.carrier s

/-- The original data iso supplies the actual shared-sort module iso. -/
private def sharedSortIso (s : K.SortType) :
    A.obj.carrier (names.val.onSort s) ≅ E.carrier s :=
  (RealizationFamilies.tensorStructureIsoOnSort e s).toModuleIso

/-- Extend those genuine shared module isos by identity outside the image. -/
private def targetCarrierIso (t : P.signature.SortType) :
    A.obj.carrier t ≅ targetCarrier names R A E t := by
  classical
  by_cases h : ∃ s, names.val.onSort s = t
  · let s := Classical.choose h
    have hs : names.val.onSort s = t := Classical.choose_spec h
    have ht : targetCarrier names R A E t = E.carrier s := by
      rw [← hs]
      exact targetCarrier_named names R A E s
    exact eqToIso (congrArg A.obj.carrier hs.symm) ≪≫
      sharedSortIso names R A E e s ≪≫ (eqToIso ht).symm
  · have ht : targetCarrier names R A E t = A.obj.carrier t :=
      Function.extend_apply' E.carrier A.obj.carrier t h
    exact (eqToIso ht).symm

/-- The chosen extension reads exactly the given data iso on shared sorts. -/
private theorem targetCarrierIso_named (s : K.SortType) :
    targetCarrierIso names R A E e (names.val.onSort s) ≪≫
        eqToIso (targetCarrier_named names R A E s) =
      sharedSortIso names R A E e s := by
  classical
  unfold targetCarrierIso
  split_ifs with h
  · have chosen : Classical.choose h = s := names.property.1 (Classical.choose_spec h)
    have ht : targetCarrier names R A E (names.val.onSort s) = E.carrier (Classical.choose h) :=
      (congrArg (targetCarrier names R A E) (Classical.choose_spec h)).symm.trans
        (targetCarrier_named names R A E (Classical.choose h))
    exact moduleIso_reindex_cast names.val.onSort A.obj.carrier E.carrier
      (sharedSortIso names R A E e) chosen (Classical.choose_spec h) ht
      (targetCarrier_named names R A E s)
  · exact (h ⟨s, rfl⟩).elim

/-- The concrete ambient structure on the replaced shared modules. -/
private def targetStructure : TensorStructure R P.signature :=
  conjugateStructure A.obj (targetCarrier names R A E)
    (fun t => (targetCarrierIso names R A E e t).toLinearEquiv)

/-- The whole preserving native iso is constructed from the carrier extension. -/
private def targetStructureIso : A.obj ≅ targetStructure names R A E e :=
  conjugateIso A.obj (targetCarrier names R A E)
    (fun t => (targetCarrierIso names R A E e t).toLinearEquiv)

/-- All original required Laws are transported through the existing iso API. -/
private def targetModel : Models P R :=
  ⟨targetStructure names R A E e, fun l =>
    (RealizationFamilies.TensorLaw.holds_iff_of_iso
      ((P.law l).mapScalars (algebraMap k R)) (targetStructureIso names R A E e)).mp
        (A.property l)⟩

/-- The model iso retains the constructed whole native arrow, with no new Law premise. -/
private def targetModelIso : A ≅ targetModel names R A E e :=
  ObjectProperty.isoMk (modelsProperty P R) (targetStructureIso names R A E e)

/-- Compare the actual named reduct of the constructed model with the original
independent target data using the original data iso. -/
private def targetReductIso :
    (fixedReduct (P := P) names R).obj (targetModel names R A E e) ≅ E :=
  ((fixedReduct (P := P) names R).mapIso (targetModelIso names R A E e)).symm ≪≫ e

/-- The actual whole reduct has exactly the prescribed carrier family. -/
private theorem targetReduct_carrier :
    ((fixedReduct (P := P) names R).obj (targetModel names R A E e)).carrier = E.carrier :=
  funext (targetCarrier_named names R A E)

/-- Every sort of the whole reduct comparison is its generated carrier cast. -/
private theorem targetReductIso_onSort (s : K.SortType) :
    (targetReductIso names R A E e).hom.onSort s =
      (eqToHom (congrFun (targetReduct_carrier names R A E e) s)).hom := by
  have shared := targetCarrierIso_named names R A E e s
  have moduleReadout :
      (targetCarrierIso names R A E e (names.val.onSort s)).symm ≪≫
          sharedSortIso names R A E e s =
        eqToIso (targetCarrier_named names R A E s) := by
    rw [← shared]
    exact Iso.symm_self_id_assoc _ _
  change ((targetCarrierIso names R A E e (names.val.onSort s)).symm ≪≫
      sharedSortIso names R A E e s).hom.hom = _
  exact congrArg (fun z => z.hom.hom) moduleReadout

/-- The entire named reduct, rather than just its sort modules, is the
independent prescribed target structure. -/
private theorem targetModel_fixed :
    (fixedReduct (P := P) names R).obj (targetModel names R A E e) = E :=
  structure_eq_of_carrier_identity (targetReduct_carrier names R A E e)
    (targetReductIso names R A E e) (targetReductIso_onSort names R A E e)

/-- The generated whole reduct iso is exactly the fixedness equality iso. -/
private theorem targetReductIso_eq :
    targetReductIso names R A E e = eqToIso (targetModel_fixed names R A E e) :=
  iso_eq_generated_eqToIso (targetReduct_carrier names R A E e)
    (targetReductIso names R A E e) (targetReductIso_onSort names R A E e)

/-- Generate an actual model fixed at the independent target data and an
original model iso whose whole named reduct is the supplied original data iso. -/
def point :
    Σ B : FixedModels (P := P) names R E,
      {u : A ≅ B.val // (fixedReduct (P := P) names R).map u.hom ≫ eqToHom B.property = e.hom} := by
  let B : FixedModels (P := P) names R E :=
    ⟨targetModel names R A E e, targetModel_fixed names R A E e⟩
  refine ⟨B, targetModelIso names R A E e, ?_⟩
  change (fixedReduct (P := P) names R).map (targetModelIso names R A E e).hom ≫
    eqToHom (targetModel_fixed names R A E e) = e.hom
  have readout : (targetReductIso names R A E e).hom =
      eqToHom (targetModel_fixed names R A E e) :=
    congrArg Iso.hom (targetReductIso_eq names R A E e)
  rw [← readout]
  change ((fixedReduct (P := P) names R).mapIso (targetModelIso names R A E e)).hom ≫
    (((fixedReduct (P := P) names R).mapIso (targetModelIso names R A E e)).symm ≪≫ e).hom = _
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

end NamedCarriers
end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}
  (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)

/-- Rebase an arbitrary original strict fixed model to the independent data
iso target, deriving the target model and the original whole reduct square. -/
def rebasePoint {D E : TensorStructure R K} (e : D ≅ E)
    (A : FixedModels (P := P) names R D) :
    Σ B : FixedModels (P := P) names R E,
      {u : A.val ≅ B.val //
        (fixedReduct (P := P) names R).map u.hom ≫ eqToHom B.property =
          eqToHom A.property ≫ e.hom} := by
  let generated := point names R A.val E (eqToIso A.property ≪≫ e)
  refine ⟨generated.1, generated.2.val, ?_⟩
  simpa only [Iso.trans_hom, eqToIso.hom] using generated.2.property

/-- The actual scalar-unit data iso refixes the actual scalar-changed model
at the original independent data; the datum is not replaced by an equality. -/
def rebaseNativeUnit (D : TensorStructure R K)
    (A : FixedModels (P := P) names R D) :
    Σ B : FixedModels (P := P) names R D,
      {u : ((fixedCoefficientChange (P := P) names (𝟙 R) D).obj A).val ≅ B.val //
        (fixedReduct (P := P) names R).map u.hom ≫ eqToHom B.property =
          eqToHom (((fixedCoefficientChange (P := P) names (𝟙 R) D).obj A).property) ≫
            (fixedDataUnit R D).hom} :=
  rebasePoint names R (fixedDataUnit R D)
    ((fixedCoefficientChange (P := P) names (𝟙 R) D).obj A)

/-- The actual native data tower refixes the iterated coefficient model
in the direct-data fiber, preserving both original data endpoints. -/
def rebaseNativeTower {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (D : TensorStructure R K) (A : FixedModels (P := P) names R D) :
    let Ab := (fixedCoefficientChange (P := P) names b D).obj A
    let Abc := (fixedCoefficientChange (P := P) names c ((fixedDataChange b).obj D)).obj Ab
    Σ B : FixedModels (P := P) names T ((fixedDataChange (b ≫ c)).obj D),
      {u : Abc.val ≅ B.val //
        (fixedReduct (P := P) names T).map u.hom ≫ eqToHom B.property =
          eqToHom Abc.property ≫ (fixedDataComposition b c D).hom} := by
  dsimp only
  exact rebasePoint names T (fixedDataComposition b c D)
    ((fixedCoefficientChange (P := P) names c ((fixedDataChange b).obj D)).obj
      ((fixedCoefficientChange (P := P) names b D).obj A))

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
