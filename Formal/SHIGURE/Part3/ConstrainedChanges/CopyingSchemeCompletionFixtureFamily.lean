import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionNativeDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeOriginalJointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.ConditionalChangePseudofunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingBasedCompletionSelectorMode

/-! # The original copied relation and its singleton parameter -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport PrimitiveDiagramCoefficientContextExamples
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The original selected name of the written nullary relation. -/
abbrev relationName := CopyingBooleanRelationContext.relationName

/-- The test is the actual identity scheme over the original coefficient. -/
abbrev identityTest : Over CopyingPrimitiveExamples.base :=
  Over.mk (𝟙 CopyingPrimitiveExamples.base)

/-- The original relation has a genuine section in the identity test. -/
theorem originalRelationSection :
    Nonempty ((copyingModel.obj.relation relationName).toSheaf.val.obj (op identityTest)) := by
  let A := CopyingBooleanRelationContext.nativeModel.obj
  let sectionMap := SHIGURE.Copying.constantSections A identityTest
  let native : Assignment A.carrier [] := Assignment.empty
  have h : native ∈ A.relation relationName := Set.mem_univ native
  exact ⟨⟨native.map sectionMap.onSort, sectionMap.relation_mem relationName native h⟩⟩

/-- Read the existence of a section of the original copied relation, on its actual test scheme. -/
noncomputable def relationValue : Bool :=
  @decide (Nonempty ((copyingModel.obj.relation relationName).toSheaf.val.obj
    (op identityTest))) (Classical.propDecidable _)

/-- The evaluation computes from the genuine satisfying section. -/
theorem relationValue_true : relationValue = true :=
  @decide_eq_true _ (Classical.propDecidable _) originalRelationSection

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end

/-! # An explicit singleton parameter and discrete evaluation -/

universe b hb c hc d hd
noncomputable section
namespace SHIGURE.ConstrainedChanges.SingletonCompletionSelectorData
open CategoryTheory SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- For the fixed diagrams after Theorem 8.12, this example chooses one discrete record
parameter so that transport introduces no choice of witness. -/
abbrev Parameter := Discrete PUnit.{1}

/-- All original witness objects form one discrete category. -/
def decoration (A : Type c) [Category.{hc} A] :
    Pseudofunctor (LocallyDiscrete Aᵒᵖ) Cat.{0,0} :=
  ((Functor.const Aᵒᵖ).obj (Cat.of Parameter)).toPseudoFunctor'

/-- Every native functor acts through the identity on this chosen parameter. -/
def parameterMap {A : Type c} [Category.{hc} A] {B : Type d} [Category.{hd} B]
    (L : A ⥤ B) : decoration A ⟶ L.op.toPseudoFunctor.comp (decoration B) where
  app _ := (𝟭 Parameter).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by intros; rfl
  naturality_id := by intros; rfl
  naturality_comp := by intros; rfl

/-- The only original witness isomorphism between the prescribed objects. -/
def parameterIso (x y : Parameter) : x ≅ y :=
  eqToIso (Subsingleton.elim x y)

/-- The singleton parameter proves heterogeneous equality of its arrows. -/
theorem parameterHomHEq {x y x' y' : Parameter} (f : x ⟶ y) (g : x' ⟶ y') : HEq f g := by
  cases Subsingleton.elim x x'
  cases Subsingleton.elim y y'
  exact heq_of_eq (Subsingleton.elim f g)

variable {B : Type b} [Category.{hb} B]
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})

/-- The parameter maps and their native units and compositors are original data. -/
def data : ParameterData.{_,_,0,0} G where
  decoration A := decoration (G.obj (.mk A))
  map f := parameterMap (G.map f.toLoc).toFunctor
  unit _ _ := parameterIso _ _
  comp _ _ _ := parameterIso _ _

/-- All five fiber equalities are computed in the singleton category. -/
theorem coherent : ParameterCoherence (data G) := by
  constructor <;> intros <;> exact parameterHomHEq _ _

variable {G} {G' : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}} (H : FamilyComparison G G')

/-- Parameter comparison over the actual native context functor. -/
def parameters (A : B) :
    (data G).decoration A ⟶ (H.app A).op.toPseudoFunctor.comp ((data G').decoration A) :=
  parameterMap (H.app A)

/-- The canonical witness comparison over each actual native interchange. -/
def witness : OriginalContextWitness H (data G) (data G') (parameters H) :=
  fun _ _ => parameterIso _ _

/-- Natural on every primitive diagram comparison, by the original singleton fiber. -/
theorem fiberNatural :
    OriginalContextFiberNatural H (data G) (data G') (parameters H) (witness H) :=
  fun {_ _} _ {_ _} _ => parameterHomHEq _ _

/-- Constant discrete observations have actual functors and naturality at all coefficients. -/
def evaluatedConstant (value : Bool) :
    FamilyComparison G (discreteValueFamily ((Functor.const B).obj Bool)) where
  app A := (Functor.const (G.obj (.mk A))).obj (Discrete.mk value)
  naturality _ := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    change (_ : Discrete.mk value ⟶ Discrete.mk value) = _
    exact Subsingleton.elim _ _)
  unit := by
    intros
    change (_ : Discrete.mk value ⟶ Discrete.mk value) = _
    exact Subsingleton.elim _ _
  composition := by
    intros
    change (_ : Discrete.mk value ⟶ Discrete.mk value) = _
    exact Subsingleton.elim _ _

end SHIGURE.ConstrainedChanges.SingletonCompletionSelectorData
end

/-! # The native scheme-indexed copying selector on the original fixed diagram -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport PrimitiveDiagramCoefficientContextExamples
open SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The scheme-indexed family uses precisely this original fixed copying diagram. -/
def overIntegerSchemes :=
  copyingOverSchemeOriginalDiagramConditionalStrictTransport choices restricted_le_retained
    (𝟭 WalkingParallelPair) Function.injective_id CopyingPrimitiveExamples.base diagram

/-- Select the original nonflat structural map in the family's genuine test category. -/
def reductionTest : CopyingSchemeCoefficientsAt CopyingPrimitiveExamples.base :=
  Under.mk reduction.op

/-- The family reaches the actual reduction arrow from its anchor. -/
theorem reductionTest_arrow :
    (Under.forget (op CopyingPrimitiveExamples.base)).map
      ((copyingSchemeCompletionAnchor CopyingPrimitiveExamples.base).arrow reductionTest) =
      reduction.op :=
  copyingSchemeCompletionAnchor_arrow CopyingPrimitiveExamples.base reductionTest

/-- The same family uses the native copying interchange at the original reduction. -/
theorem reductionTest_interchange :
    type_of% (copyingContextJointComparison_naturality choices restricted_le_retained reduction.op) :=
  copyingContextJointComparison_naturality choices restricted_le_retained reduction.op

/-- For coefficient change in Theorem 8.12, the copying example uses schemes over `Spec ℤ` with
arrows reversed to act by pullback. -/
abbrev Coefficients := CopyingSchemeCoefficientsAt CopyingPrimitiveExamples.base

/-- The forgetful functor supplies the underlying scheme of each test for the coefficient
action of Theorem 8.12. -/
abbrev tests : Coefficients ⥤ Schemeᵒᵖ := Under.forget _

/-- The identity of `Spec ℤ` is initial among the reversed tests. Its structural arrows
transport the fixed diagram of Definition 8.11 to every test. -/
abbrev anchor := copyingSchemeCompletionAnchor CopyingPrimitiveExamples.base

/-- In Theorem 8.12, step 5, the supported inclusion of the Boolean contexts induces
restriction of the copied models across all scheme tests. -/
abbrev actualContext := copyingJointSchemeContext choices tests restricted_le_retained

/-- The parallel pair in this example of Theorem 8.12 uses primitive records over each test
with both the state and the relation in scope. -/
abbrev retainedRecords :=
  nativeTestedPrimitiveDiagramRecordFamily
    (choices.copyingContextFamily retained) tests WalkingParallelPair

/-- For the restriction in Theorem 8.12, step 5, the same parallel shape indexes primitive
records over the state-only context at each test. -/
abbrev restrictedRecords :=
  nativeTestedPrimitiveDiagramRecordFamily
    (choices.copyingContextFamily restricted) tests WalkingParallelPair

/-- The comparison in Theorem 8.12, step 5, acts on the parallel-pair records by the chosen
restriction of copied models over each scheme. -/
abbrev originalContext :=
  originalTestedPrimitiveContext (choices.copyingContextFamily retained)
    (choices.copyingContextFamily restricted) tests WalkingParallelPair actualContext

/-- Both sides admit every well-formed primitive copying diagram with the singleton parameter. -/
def retainedAdmitted (S : Coefficients) :
    NativeDecoratedTransport.Records ((data retainedRecords).decoration S) → Prop :=
  fun _ => True

/-- Restriction retains exactly the same independent singleton parameter condition. -/
def restrictedAdmitted (S : Coefficients) :
    NativeDecoratedTransport.Records ((data restrictedRecords).decoration S) → Prop :=
  fun _ => True

/-- Copy the observed value and the independent Boolean witness to every scheme test. -/
abbrev values : Coefficients ⥤ Type := (Functor.const Coefficients).obj Bool

-- Keep dependent coefficient lets as lets in this closed specialization.
-- Lean still kernel-checks the untransformed original application.
set_option cleanup.letToHave false in
/-- The actual mode now consumes the original admitted record data, both evaluations and V. -/
def jointStrictFamily :=
  overIntegerSchemes
    (data retainedRecords) (data restrictedRecords)
    (parameters originalContext) (witness originalContext) (fiberNatural originalContext)
    (coherent retainedRecords) (coherent restrictedRecords)
    (fun _ _ => parameterHomHEq _ _) (fun {_ _ _} _ _ _ => parameterHomHEq _ _)
    retainedAdmitted restrictedAdmitted (fun {_ _} _ _ _ => trivial)
    (fun {_ _} _ _ _ => trivial) (fun _ _ _ => trivial)
    values values values values
    (evaluatedConstant relationValue) (evaluatedConstant relationValue)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intros
      change (_ : Discrete.mk relationValue ⟶ Discrete.mk relationValue) = _
      exact Subsingleton.elim _ _))
    (fun _ => Iso.refl _)

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
