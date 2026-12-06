import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCoreEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictHomFiber
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMapExamples

/-! # Original set mixed data in actual total and context semantics

The dependent sum below retains the original permitted theory index and the
independent models. Its primitive fields are original carrier functions and
translated equations, rather than a completed semantic arrow. The completed
Part I map equivalence generates both directions. The actual native context
functor then transports these original data, retaining its full χ component.
The literal fixed-model consumer also retains the original fixed identity.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetTotalConsumers

open CategoryTheory Opposite SetTheory

/-- Whole comparison recovery is proved before substituting a concrete mixed-model category. -/
private theorem equivalence_hom_roundtrip {C E : Type*} [Category* C] [Category* E]
    (e : C ≌ E) {X Y : C} (g : X ⟶ Y) :
    (e.unitIso.app X).hom ≫ e.inverse.map (e.functor.map g) ≫ (e.unitIso.app Y).inv = g := by
  have natural : (e.unitIso.app X).hom ≫ e.inverse.map (e.functor.map g) =
      g ≫ (e.unitIso.app Y).hom := e.unit_naturality g
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun q => q ≫ (e.unitIso.app Y).inv) natural)


variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- The original indices, independent selected models and their primitive H, without new comparisons. -/
abbrev RawChange (U : D.ClosedContextFamily) :=
  Σ i : J, Σ l : J, Σ v : i ⟶ l,
    Σ A : Model (DeclarationContext.Selected.theory (U.val i)), Σ B : Model (DeclarationContext.Selected.theory (U.val l)),
      PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B

/-- Evaluate the actual original primitive conditions in the existing total category. -/
def toArrow (U : D.ClosedContextFamily) (X : RawChange D U) :
    Arrow (TotalCategory (D.models U).toPseudoFunctor') :=
  Arrow.mk (show (⟨X.1, X.2.2.2.1⟩ : TotalCategory (D.models U).toPseudoFunctor') ⟶
    ⟨X.2.1, X.2.2.2.2.1⟩ from ⟨X.2.2.1, X.2.2.2.2.2.toModelHom⟩)

/-- Every actual arrow supplies its original independent models and original primitive family. -/
def ofArrow (U : D.ClosedContextFamily)
    (a : Arrow (TotalCategory (D.models U).toPseudoFunctor')) : RawChange D U :=
  ⟨a.left.base, a.right.base, a.hom.base, a.left.fiber, a.right.fiber,
    PrimitiveModelMap.ofModelHom a.hom.fiber⟩

/-- The complete actual arrow, including both dependent endpoints, is recovered. -/
theorem toArrow_ofArrow (U : D.ClosedContextFamily)
    (a : Arrow (TotalCategory (D.models U).toPseudoFunctor')) :
    toArrow D U (ofArrow D U a) = a := by
  rcases a with ⟨⟨i, A⟩, ⟨l, B⟩, ⟨v, f⟩⟩
  change Arrow.mk (T := TotalCategory (D.models U).toPseudoFunctor')
    (show (⟨i, A⟩ : TotalCategory (D.models U).toPseudoFunctor') ⟶ ⟨l, B⟩ from
      ⟨v, (PrimitiveModelMap.ofModelHom f).toModelHom⟩) = _
  rw [PrimitiveModelMap.toModelHom_ofModelHom]
  rfl

/-- Both original theories, models and the entire raw H survive the reverse construction. -/
theorem ofArrow_toArrow (U : D.ClosedContextFamily) (X : RawChange D U) :
    ofArrow D U (toArrow D U X) = X := by
  rcases X with ⟨i, l, v, A, B, H⟩
  change (⟨i, l, v, A, B, PrimitiveModelMap.ofModelHom H.toModelHom⟩ : RawChange D U) = _
  rw [PrimitiveModelMap.ofModelHom_toModelHom]

/-- Whole recovery is a bijection of original data, without a new mixed category. -/
def arrowEquiv (U : D.ClosedContextFamily) :
    RawChange D U ≃ Arrow (TotalCategory (D.models U).toPseudoFunctor') where
  toFun := toArrow D U
  invFun := ofArrow D U
  left_inv := ofArrow_toArrow D U
  right_inv := toArrow_ofArrow D U

/-- Evaluation retains the original H at every source sort and every source value. -/
theorem toArrow_value (U : D.ClosedContextFamily) (X : RawChange D U)
    (s : (DeclarationContext.Selected.theory (U.val X.1)).signature.SortType)
    (x : X.2.2.2.1.obj.carrier s) :
    (toArrow D U X).hom.fiber.hom.onSort s x = X.2.2.2.2.2.onSort s x := rfl

/-- Actual native declaration restriction generates the changed original raw data. -/
def restrict {U V : D.ClosedContextFamily} (inside : U ≤ V) (X : RawChange D V) : RawChange D U :=
  ofArrow D U ((D.contextModelRestriction inside).mapArrow.obj (toArrow D V X))

/-- The complete restricted original H evaluates to the actual whole mapped arrow. -/
theorem restrict_arrow {U V : D.ClosedContextFamily} (inside : U ≤ V) (X : RawChange D V) :
    toArrow D U (restrict D inside X) =
      (D.contextModelRestriction inside).mapArrow.obj (toArrow D V X) :=
  toArrow_ofArrow D U _

/-- Readback of every actual restricted native map retains its whole χ-composed state. -/
theorem restrict_state {U V : D.ClosedContextFamily} (inside : U ≤ V) (X : RawChange D V) :
    HEq (toArrow D U (restrict D inside X)).hom.fiber
      (((DeclarationContext.Selected.modelRestriction (inside X.1)).map (toArrow D V X).hom.fiber) ≫
        (D.contextCoefficientFamily.interchange (homOfLE inside).op X.2.2.1).hom.app
          X.2.2.2.2.1) := by
  change HEq (PrimitiveModelMap.ofModelHom
    ((D.contextModelRestriction inside).map (toArrow D V X).hom).fiber).toModelHom _
  rw [PrimitiveModelMap.toModelHom_ofModelHom]
  exact D.contextModelRestriction_state inside (toArrow D V X).hom

/-- All independent α,β and state isomorphisms are exactly every actual comparison. -/
def comparisonEquiv (U : D.ClosedContextFamily) (X Y : RawChange D U) :
    TotalComparison (D.models U).toPseudoFunctor' (toArrow D U X).hom (toArrow D U Y).hom ≃
      (change (TotalCategory (D.models U).toPseudoFunctor') (toArrow D U X).hom ⟶
        change (TotalCategory (D.models U).toPseudoFunctor') (toArrow D U Y).hom) :=
  totalComparisonChangeHomEquiv _ _ _

/-- Extract all original independent comparison data from any actual total comparison. -/
def recoverComparison (U : D.ClosedContextFamily)
    {a b : Arrow (TotalCategory (D.models U).toPseudoFunctor')}
    (g : (Core.mk a : ChangeGroupoid (TotalCategory (D.models U).toPseudoFunctor')) ⟶ Core.mk b) :
    TotalComparison (D.models U).toPseudoFunctor'
      (toArrow D U (ofArrow D U a)).hom (toArrow D U (ofArrow D U b)).hom :=
  (comparisonEquiv D U (ofArrow D U a) (ofArrow D U b)).symm
    ((eqToIso (congrArg Core.mk (toArrow_ofArrow D U a))).hom ≫ g ≫
      (eqToIso (congrArg Core.mk (toArrow_ofArrow D U b))).inv)

/-- Reverse extraction and reconstruction restore the entire actual comparison, including both inverses. -/
theorem recoverComparison_actual (U : D.ClosedContextFamily)
    {a b : Arrow (TotalCategory (D.models U).toPseudoFunctor')}
    (g : (Core.mk a : ChangeGroupoid (TotalCategory (D.models U).toPseudoFunctor')) ⟶ Core.mk b) :
    (eqToIso (congrArg Core.mk (toArrow_ofArrow D U a))).inv ≫
        comparisonEquiv D U (ofArrow D U a) (ofArrow D U b) (recoverComparison D U g) ≫
      (eqToIso (congrArg Core.mk (toArrow_ofArrow D U b))).hom = g := by
  unfold recoverComparison
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Changing every coefficient of the set realization keeps the actual native state functor. -/
theorem coefficient_native {B : Type*} [Category* B] (U : D.ClosedContextFamily)
    {R S : B} (b : R ⟶ S) (i : J) :
    (D.setContextCoefficientFamily B U).coefficientChange b i =
      𝟭 (Model (DeclarationContext.Selected.theory (U.val i))) := D.setContextCoefficientFamily_change B U b i

section Literal

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Read every literal mixed model's original fixed H into the actual primitive model-map API. -/
def literalRaw (f : P ⟶ Q) (data : Structure K) (C : LiteralMixed.ComparisonFixedModel f data) :
    PrimitiveModelMap (LiteralMixed.representative f)
      (LiteralMixed.readSource f data C).model (LiteralMixed.readTarget f data C).model :=
  PrimitiveModelMap.ofModelHom (LiteralMixed.representativeModelHom f data _ _
    (LiteralMixed.comparisonStateHom f data C))

/-- The literal model supplies its same original functions in the all-theory total presentation. -/
def literalTotal (f : P ⟶ Q) (data : Structure K) (C : LiteralMixed.ComparisonFixedModel f data) :
    PrimitiveChangeObject := PrimitiveChangeObject.mk (LiteralMixed.representative f) (literalRaw f data C)

/-- The total state reads the entire original representative-valued fixed-model map. -/
theorem literalTotal_value (f : P ⟶ Q) (data : Structure K)
    (C : LiteralMixed.ComparisonFixedModel f data) (s : P.theory.signature.SortType)
    (x : (LiteralMixed.readSource f data C).model.obj.carrier s) :
    (TotalModel.state (literalTotal f data C).comparison).hom.onSort s x =
      (LiteralMixed.representativeModelHom f data _ _
        (LiteralMixed.comparisonStateHom f data C)).hom.onSort s x := rfl

/-- Reassembling any original literal core object retains the same entire actual total arrow. -/
theorem literalCore_total_recovery (f : P ⟶ Q) (data : Structure K)
    (C : Core (LiteralMixed.ComparisonFixedModel f data)) :
    literalTotal (K := K) (P := P) (Q := Q) f data
      (((LiteralMixed.comparisonCoreEquivalence (K := K) (P := P) (Q := Q) f data).inverse.obj
        ((LiteralMixed.comparisonCoreEquivalence (K := K) (P := P) (Q := Q) f data).functor.obj C)).of) =
      literalTotal (K := K) (P := P) (Q := Q) f data C.of := by
  have whole : (LiteralMixed.comparisonCoreEquivalence (K := K) (P := P) (Q := Q) f data).inverse.obj
      ((LiteralMixed.comparisonCoreEquivalence (K := K) (P := P) (Q := Q) f data).functor.obj C) = C :=
    LiteralMixed.comparisonCoreEquivalence_inverse_obj_obj f data C
  exact congrArg (fun c : Core (LiteralMixed.ComparisonFixedModel f data) =>
    literalTotal (K := K) (P := P) (Q := Q) f data c.of) whole

/-- Every original actual literal comparison survives forward/inverse core transport. -/
theorem literalCore_map_recovery (f : P ⟶ Q) (data : Structure K)
    {C C' : Core (LiteralMixed.ComparisonFixedModel f data)} (g : C ⟶ C') :
    ((LiteralMixed.comparisonCoreEquivalence f data).unitIso.app C).hom ≫
        (LiteralMixed.comparisonCoreEquivalence f data).inverse.map
          ((LiteralMixed.comparisonCoreEquivalence f data).functor.map g) ≫
      ((LiteralMixed.comparisonCoreEquivalence f data).unitIso.app C').inv = g :=
  equivalence_hom_roundtrip (LiteralMixed.comparisonCoreEquivalence f data) g

/-- Every actual strict endpoint-fiber model supplies the original full total state map. -/
def literalFiberTotal (f : P ⟶ Q) (data : Structure K)
    (A : P.fixedModels data) (B : Q.fixedModels data)
    (C : LiteralMixed.StrictEndpointFiber f data A B) : PrimitiveChangeObject :=
  PrimitiveChangeObject.mk (LiteralMixed.representative f)
    (PrimitiveModelMap.ofModelHom (LiteralMixed.representativeModelHom f data A B
      (LiteralMixed.strictEndpointHomEquiv f data A B C)))

/-- The total state from the entire strict fiber reads its original completed raw family. -/
theorem literalFiberTotal_value (f : P ⟶ Q) (data : Structure K)
    (A : P.fixedModels data) (B : Q.fixedModels data)
    (C : LiteralMixed.StrictEndpointFiber f data A B)
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (congrArg B.model.obj.carrier (congrFun (LiteralMixed.representative_onSort f) s))
      ((TotalModel.state (literalFiberTotal (K := K) (P := P) (Q := Q) f data A B C).comparison).hom.onSort s x) =
      LiteralMixed.completeMaps f data A B
        (LiteralMixed.strictFiberLawfulEquiv f data A B C).val s x := by
  exact (LiteralMixed.representativeModelHom_apply f data A B
    (LiteralMixed.strictEndpointHomEquiv f data A B C) s x).trans
    (LiteralMixed.strictEndpointHomEquiv_apply f data A B C s x)

/-- Every whole original FixedHom reaches the same total arrow through actual strict-fiber completion. -/
theorem literalFiberTotal_all_hom (f : P ⟶ Q) (data : Structure K)
    (A : P.fixedModels data) (B : Q.fixedModels data)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback data f).obj B)) :
    literalFiberTotal (K := K) (P := P) (Q := Q) f data A B
      ((LiteralMixed.strictEndpointHomEquiv f data A B).symm g) =
      PrimitiveChangeObject.mk (LiteralMixed.representative f)
        (PrimitiveModelMap.ofModelHom (LiteralMixed.representativeModelHom f data A B g)) := by
  unfold literalFiberTotal
  rw [LiteralMixed.strictEndpointHomEquiv_right_inverse]

end Literal

section Examples
open PrimitiveComparisonExamples PrimitiveTotalComparisonBasicExamples

/-- The accepted all-theory equivalence retains the original noninvertible constant-false change. -/
theorem noninvertible_actual_roundtrip :
    (primitiveTotalComparisonEquivalence.inverse.obj
      (primitiveTotalComparisonEquivalence.functor.obj falseObject)) = falseObject ∧
      ¬ IsIso falseObject.comparison :=
  ⟨primitiveTotalComparisonInverse_obj_forward falseObject, false_not_isIso⟩

/-- Independent lawful endpoints with the wrong original identity H fail actual domain preservation. -/
theorem wrong_domain_no_primitive :
    ¬ ∃ H : PrimitiveModelMap interpretation (model false true) (model false false),
      H.onSort = (fun _ x => x) := by
  rintro ⟨H, same⟩
  apply full_to_restricted_domain_fails
  simpa only [same] using H.preserves

end Examples
end SHIGURE.SemanticChanges.NativeSetTotalConsumers
