import Formal.SHIGURE.Part3.SemanticChanges.NativeSetLiteralTotalRecovery
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryEmptyExamples
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryCoherence

/-! # A commuting actual Set comparison that moves the fixed Bool carrier

Use the original one-sort Bool model with every declaration fixed.
The ambient ordinary source and target maps both negate the Boolean
carrier. They commute with the literal identity change in the actual
Set total category. Reading this comparison as a literal fixed
comparison would have to recover a Boolean negation as a fixed map.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetLiteralTotalComparisonRejection

open CategoryTheory LiteralMixed NativeSetTotalConsumers
open ClosedFixedTheoryEmptyExamples

private abbrev P := emptyCarrierTheory
private abbrev data := boolStructure
private abbrev f : P ⟶ P := 𝟙 P

/-- The original Boolean carrier is prescribed on the whole one-sort vocabulary. -/
private def endpoint : P.fixedModels data :=
  ⟨boolModel, SignatureNames.restrict_identity data⟩

/-- Assemble the actual literal model from the original fixed identity state. -/
def fixture : ComparisonFixedModel f data :=
  (comparisonSemanticDataEquiv f data).symm ⟨endpoint, endpoint, (ClosedFixedTheory.eta data P).hom.app endpoint⟩

private abbrev source := readSource f data fixture
private abbrev target := readTarget f data fixture

private theorem sourceCarrier (s : Unit) : source.model.obj.carrier s = Bool :=
  source.carrier_eq s

private theorem targetCarrier (s : Unit) : target.model.obj.carrier s = Bool :=
  target.carrier_eq s

private theorem literalStatePoint (s : Unit) (x : source.model.obj.carrier s) :
    cast (targetCarrier ((representative f).onSort s)) ((literalRaw f data fixture).onSort s x) =
      cast (sourceCarrier s) x := by
  cases s
  let g := comparisonStateHom f data fixture
  have representativePoint := representativeModelHom_apply f data source target g () x
  have point := congrArg (cast (targetCarrier (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) ())))
    representativePoint
  change cast (targetCarrier _) (cast _ ((literalRaw f data fixture).onSort () x)) =
    cast (targetCarrier _) (cast _ ((FixedModel.Hom.modelHom g).hom.onSort () x)) at point
  have fixedPoint := FixedModel.Hom.fixes g () x
  change (FixedModel.Hom.modelHom g).hom.onSort () x = _ at fixedPoint
  rw [fixedPoint] at point
  simpa only [cast_cast] using point

private def boolNegation : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def carrierNegation {X : Type} (agree : X = Bool) : X ≃ X :=
  (Equiv.cast agree).trans (boolNegation.trans (Equiv.cast agree).symm)

private def carrierMap (A : Model P.theory) (map : ∀ s, A.obj.carrier s → A.obj.carrier s) :
    A ⟶ A :=
  ObjectProperty.homMk {
    onSort := map
    total_comm := fun n => nomatch n
    relation_mem := fun n => nomatch n
    partial_mem := fun n => nomatch n
    partial_comm := fun n => nomatch n
    quantity_comm := fun n => nomatch n }

private def negateModel (A : Model P.theory) (carrier : ∀ s, A.obj.carrier s = Bool) : A ≅ A where
  hom := carrierMap A (fun s => carrierNegation (carrier s))
  inv := carrierMap A (fun s => (carrierNegation (carrier s)).symm)
  hom_inv_id := by
    apply Model.hom_ext
    intro s x
    exact (carrierNegation (carrier s)).symm_apply_apply x
  inv_hom_id := by
    apply Model.hom_ext
    intro s x
    exact (carrierNegation (carrier s)).apply_symm_apply x

private theorem negateModel_apply (A : Model P.theory) (carrier : ∀ s, A.obj.carrier s = Bool)
    (s : Unit) (x : A.obj.carrier s) :
    cast (carrier s) ((negateModel A carrier).hom.hom.onSort s x) = !(cast (carrier s) x) := by
  change cast (carrier s) (cast (carrier s).symm (!(cast (carrier s) x))) = _
  simp only [cast_cast, cast_eq]

private abbrev sourceNegation := negateModel source.model sourceCarrier
private abbrev targetNegation := negateModel target.model targetCarrier

/-- Both ambient endpoint isomorphisms commute with the complete original representative-valued state. -/
def ambientPrimitive :
    PrimitiveComparison (literalPrimitive f data fixture) (literalPrimitive f data fixture) where
  sourceIso := sourceNegation
  targetIso := targetNegation
  comm s x := by
    change (literalRaw f data fixture).onSort s (sourceNegation.hom.hom.onSort s x) =
      targetNegation.hom.hom.onSort ((representative f).onSort s)
        ((literalRaw f data fixture).onSort s x)
    apply (Equiv.cast (targetCarrier ((representative f).onSort s))).injective
    simp only [Equiv.cast_apply, negateModel_apply, literalStatePoint]

/-- The comparison is an actual arrow isomorphism in the Set total change groupoid. -/
def ambientComparison :
    (literalTotal f data fixture).toCore ⟶ (literalTotal f data fixture).toCore :=
  primitiveTotalComparisonFunctor.map (PrimitiveTotalComparison.toHom (fixedPrimitiveRawComparison ambientPrimitive))

private theorem sameData_source {S T : Theory} {i : Interpretation S T}
    (X : PrimitiveComparisonGroupoid i)
    (a a' : X.source ≅ X.source) (b b' : X.target ≅ X.target)
    (same : fixedPrimitiveEndpointData X X a b = fixedPrimitiveEndpointData X X a' b') :
    a = a' := by
  change (⟨Iso.refl S, Iso.refl T,
      a ≪≫ primitiveIdentityStateIso S X.source, b ≪≫ primitiveIdentityStateIso T X.target⟩ :
      SetTotalComparisonData (fixedPrimitiveObject X).sourceTotal (fixedPrimitiveObject X).targetTotal
        (fixedPrimitiveObject X).sourceTotal (fixedPrimitiveObject X).targetTotal) =
    ⟨Iso.refl S, Iso.refl T,
      a' ≪≫ primitiveIdentityStateIso S X.source, b' ≪≫ primitiveIdentityStateIso T X.target⟩ at same
  have targets := eq_of_heq (Sigma.mk.inj same).2
  have states := eq_of_heq (Sigma.mk.inj targets).2
  have sourceState := congrArg Prod.fst states
  have normalized := congrArg
    (fun e => e ≪≫ (primitiveIdentityStateIso S X.source).symm) sourceState
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using normalized

/-- The actual commuting comparison cannot be read as a literal fixed comparison.
Its source state negates the original Boolean value false at the shared sort. -/
theorem ambientComparison_not_fixed : ¬ IsLiteralFixedComparison f data ambientComparison := by
  intro fixed
  let e := literalComparisonOfTotal f data fixed
  have evaluated : literalTotalComparison f data e = ambientComparison :=
    literalTotalComparison_ofTotal f data fixed
  have comparisonData :
      literalTotalRawComparison f data e = fixedPrimitiveRawComparison ambientPrimitive :=
    (setTotalComparisonChangeHomEquiv _ _).injective evaluated
  have dataAgree := congrArg Subtype.val comparisonData
  rw [literalTotalRawComparison_data] at dataAgree
  change fixedPrimitiveEndpointData (literalPrimitive f data fixture) (literalPrimitive f data fixture)
      (FixedModel.forget.mapIso (readSourceIso f data e))
      (FixedModel.forget.mapIso (readTargetIso f data e)) =
    fixedPrimitiveEndpointData (literalPrimitive f data fixture) (literalPrimitive f data fixture)
      sourceNegation targetNegation at dataAgree
  have sourceAgree := sameData_source (literalPrimitive f data fixture) _ _ _ _ dataAgree
  let x := cast (sourceCarrier ()).symm false
  have fixedPoint : (FixedModel.forget.mapIso (readSourceIso f data e)).hom.hom.onSort () x = x := by
    change (FixedModel.Hom.modelHom (readSourceIso f data e).hom).hom.onSort () x = x
    simpa only [cast_eq] using FixedModel.Hom.fixes (readSourceIso f data e).hom () x
  rw [sourceAgree] at fixedPoint
  have negated := negateModel_apply source.model sourceCarrier () x
  rw [fixedPoint] at negated
  have original : cast (sourceCarrier ()) x = false := by
    dsimp only [x]
    simp only [cast_cast, cast_eq]
  rw [original] at negated
  exact Bool.noConfusion negated

end SHIGURE.SemanticChanges.NativeSetLiteralTotalComparisonRejection
