import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedPrimitiveMaps
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # Original copying changes, fixed endpoints and their total arrows

The two independent native models and the original primitive state map
determine the full total arrow. Raw readback preserves those data and all
independent comparisons. The fixed interpretation readouts keep the original
whole native Hom and the original specified endpoint fiber.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Original indices and the existing independent native primitive-change record. -/
structure RawChange (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) where
  /-- The independently supplied original source index. -/
  source : J
  /-- The independently supplied original target index. -/
  target : J
  /-- The entire original quotient theory arrow between the two indices. -/
  theoryArrow : source ⟶ target
  /-- The existing independent locally split endpoint models and every primitive-preserving sheaf map. -/
  change : CopyingTheory.PrimitiveChange (B₀ := R.unop)
    (U.property.representative theoryArrow).restrictedInterpretation

/-- Primitive translated equations generate the actual original total arrow. -/
def toArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X : RawChange D U R) :
    Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor') :=
  Arrow.mk (show (⟨X.source, X.change.source⟩ : TotalCategory (D.copyingModels U R).toPseudoFunctor') ⟶
    ⟨X.target, X.change.target⟩ from ⟨X.theoryArrow, X.change.comparison.toModelHom⟩)

/-- Every actual total arrow supplies the whole original independent sheaf models and H. -/
def ofArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (a : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')) : RawChange D U R :=
  ⟨a.left.base, a.right.base, a.hom.base,
    ⟨a.left.fiber, a.right.fiber, CopyingTheory.PrimitiveModelMap.ofModelHom a.hom.fiber⟩⟩

/-- The original native total arrow is recovered as a whole, not up to a selected preimage. -/
theorem toArrow_ofArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (a : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')) :
    toArrow D U R (ofArrow D U R a) = a := by
  rcases a with ⟨⟨i, A⟩, ⟨l, B⟩, ⟨v, f⟩⟩
  change Arrow.mk (T := TotalCategory (D.copyingModels U R).toPseudoFunctor')
    (show (⟨i, A⟩ : TotalCategory (D.copyingModels U R).toPseudoFunctor') ⟶ ⟨l, B⟩ from
      ⟨v, (CopyingTheory.PrimitiveModelMap.ofModelHom f).toModelHom⟩) = _
  rw [CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom]
  rfl

/-- The entire original dependent sum survives, including both independent local model choices. -/
theorem ofArrow_toArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X : RawChange D U R) :
    ofArrow D U R (toArrow D U R X) = X := by
  rcases X with ⟨i, l, v, A, B, H⟩
  change (⟨i, l, v, ⟨A, B, CopyingTheory.PrimitiveModelMap.ofModelHom H.toModelHom⟩⟩ : RawChange D U R) = _
  rw [CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom]

/-- The original raw data present every actual total arrow, without a new mixed category. -/
def arrowEquiv (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    RawChange D U R ≃ Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor') where
  toFun := toArrow D U R
  invFun := ofArrow D U R
  left_inv := ofArrow_toArrow D U R
  right_inv := toArrow_ofArrow D U R

/-- The whole carrier sheaf arrow, and hence every section at every test object, is unchanged. -/
theorem toArrow_carrier (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X : RawChange D U R)
    (s : (DeclarationContext.Selected.theory (U.val X.source)).signature.SortType) :
    (toArrow D U R X).hom.fiber.hom.onSort s = X.change.comparison.val s := rfl

/-- All α,β and native state isomorphisms use the existing complete κ-square comparison API. -/
def comparisonEquiv (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X Y : RawChange D U R) :
    TotalComparison (D.copyingModels U R).toPseudoFunctor' (toArrow D U R X).hom (toArrow D U R Y).hom ≃
      (change (TotalCategory (D.copyingModels U R).toPseudoFunctor') (toArrow D U R X).hom ⟶
        change (TotalCategory (D.copyingModels U R).toPseudoFunctor') (toArrow D U R Y).hom) :=
  totalComparisonChangeHomEquiv _ _ _

/-- Recover every independent α, β and native state comparison from an actual whole comparison. -/
def recoverComparison (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    {a b : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')}
    (g : (Core.mk a : ChangeGroupoid (TotalCategory (D.copyingModels U R).toPseudoFunctor')) ⟶ Core.mk b) :
    TotalComparison (D.copyingModels U R).toPseudoFunctor'
      (toArrow D U R (ofArrow D U R a)).hom (toArrow D U R (ofArrow D U R b)).hom :=
  (comparisonEquiv D U R (ofArrow D U R a) (ofArrow D U R b)).symm
    ((eqToIso (congrArg Core.mk (toArrow_ofArrow D U R a))).hom ≫ g ≫
      (eqToIso (congrArg Core.mk (toArrow_ofArrow D U R b))).inv)

/-- Reading and reconstructing restores the entire comparison, including both inverse endpoints. -/
theorem recoverComparison_actual (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    {a b : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')}
    (g : (Core.mk a : ChangeGroupoid (TotalCategory (D.copyingModels U R).toPseudoFunctor')) ⟶ Core.mk b) :
    (eqToIso (congrArg Core.mk (toArrow_ofArrow D U R a))).inv ≫
        comparisonEquiv D U R (ofArrow D U R a) (ofArrow D U R b) (recoverComparison D U R g) ≫
      (eqToIso (congrArg Core.mk (toArrow_ofArrow D U R b))).hom = g := by
  unfold recoverComparison
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

section OriginalInterpretation
variable {S T : Theory.{u}} {X : Scheme.{u}} (i : Interpretation S T)
  {A : CopyingTheory.Models S X} {B : CopyingTheory.Models T X}

/-- Any original interpretation and arbitrary native raw H generate their actual all-theory total arrow. -/
def originalArrow (H : CopyingTheory.PrimitiveModelMap i A B) :
    Arrow (TotalCategory (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor') :=
  Arrow.mk (show (⟨S, A⟩ : TotalCategory (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor') ⟶
    ⟨T, B⟩ from ⟨Theory.ofInterpretation i, H.toModelHom⟩)

/-- The all-theory total state is the entire original carrier sheaf map, with every section retained. -/
theorem originalArrow_carrier (H : CopyingTheory.PrimitiveModelMap i A B) (s : S.signature.SortType) :
    (originalArrow i H).hom.fiber.hom.onSort s = H.val s := rfl

/-- Independent native fixed data are consumed through the completed whole fixed-Hom correspondence. -/
theorem fixed_raw_to_total {K : Signature.{u}} (names : Subsignature K S.signature)
    (data : SheafStructure K (Scheme.zariskiTopology.over X))
    (A' : CopyingTheory.FixedCopyingModel names data)
    (fixedB : Copying.restrictDeclarations names.val ((CopyingTheory.pullback i X).obj B).obj = data)
    (H : CopyingTheory.FixedPrimitiveModelMap i names data A' B fixedB) (s : S.signature.SortType) :
    (originalArrow i (CopyingTheory.PrimitiveModelMap.ofModelHom
      (CopyingTheory.FixedCopyingModel.Hom.modelHom
        (CopyingTheory.fixedPrimitiveHomEquiv i names data A' B fixedB H)))).hom.fiber.hom.onSort s =
      H.val.val s := rfl

/-- Consume the entire completed specified-endpoint fiber, including its supplied identifications. -/
def endpointFiberRaw (C : CopyingTheory.PrimitiveEndpointFiber i A B) :
    CopyingTheory.PrimitiveModelMap i A B :=
  CopyingTheory.PrimitiveModelMap.ofModelHom
    ((CopyingTheory.primitiveEndpointFiberEquivalence i A B).functor.obj C).as

/-- The strict endpoint completion produces an actual original all-theory total arrow. -/
def endpointFiberTotal (C : CopyingTheory.PrimitiveEndpointFiber i A B) :
    Arrow (TotalCategory (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor') :=
  originalArrow i (endpointFiberRaw i C)

/-- Strict completion followed by readback restores the whole original primitive H. -/
theorem endpointFiberRaw_all_raw (H : CopyingTheory.PrimitiveModelMap i A B) :
    endpointFiberRaw i (CopyingTheory.primitiveStrictObject i A B H.toModelHom) = H := by
  change CopyingTheory.PrimitiveModelMap.ofModelHom
    (CopyingTheory.strictPrimitiveHom (CopyingTheory.primitiveStrictObject i A B H.toModelHom)) = H
  rw [CopyingTheory.strictPrimitiveHom_strictObject,
    CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom]

/-- Every original whole native Hom is represented, with no rank or invertibility condition. -/
theorem endpointFiberTotal_all_hom (f : A ⟶ (CopyingTheory.pullback i X).obj B) :
    endpointFiberTotal i (CopyingTheory.primitiveStrictObject i A B f) =
      originalArrow i (CopyingTheory.PrimitiveModelMap.ofModelHom f) := by
  change originalArrow i (CopyingTheory.PrimitiveModelMap.ofModelHom
    (CopyingTheory.strictPrimitiveHom (CopyingTheory.primitiveStrictObject i A B f))) = _
  rw [CopyingTheory.strictPrimitiveHom_strictObject]

/-- The actual total state is the completed whole native model Hom. -/
theorem endpointFiberTotal_whole (C : CopyingTheory.PrimitiveEndpointFiber i A B) :
    (endpointFiberTotal i C).hom.fiber = CopyingTheory.strictPrimitiveHom C :=
  CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom _

/-- All sections of all native carrier sheaves retain both supplied endpoint identifications. -/
theorem endpointFiberTotal_apply (C : CopyingTheory.PrimitiveEndpointFiber i A B)
    (s : S.signature.SortType) (V : (Over X)ᵒᵖ) (x : (A.obj.carrier s).val.obj V) :
    ((endpointFiberTotal i C).hom.fiber.hom.onSort s).val.app V x =
      ((CopyingTheory.primitiveTargetIdentification C).hom.hom.onSort (i.onSort s)).val.app V
        ((C.fst.comparison.val s).val.app V
          (((CopyingTheory.primitiveSourceIdentification C).inv.hom.onSort s).val.app V x)) := by
  rw [endpointFiberTotal_whole]
  exact CopyingTheory.strictPrimitiveHom_apply C s V x

/-- Fixed reduct completion preserves the whole original H, in addition to its shared identities. -/
theorem fixed_raw_whole {K : Signature.{u}} (names : Subsignature K S.signature)
    (data : SheafStructure K (Scheme.zariskiTopology.over X))
    (A' : CopyingTheory.FixedCopyingModel names data)
    (fixedB : Copying.restrictDeclarations names.val ((CopyingTheory.pullback i X).obj B).obj = data)
    (H : CopyingTheory.FixedPrimitiveModelMap i names data A' B fixedB) :
    CopyingTheory.PrimitiveModelMap.ofModelHom
      (CopyingTheory.FixedCopyingModel.Hom.modelHom
        (CopyingTheory.fixedPrimitiveHomEquiv i names data A' B fixedB H)) = H.val :=
  congrArg Subtype.val (CopyingTheory.fixedPrimitiveHomEquiv_raw_roundtrip i names data A' B fixedB H)

end OriginalInterpretation

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
