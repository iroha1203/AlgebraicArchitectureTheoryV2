import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # A named application of the original based completion compiler -/

noncomputable section
universe r hr j hj k hk a ha b hb w hw
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type r} [Category.{hr} B] (anchor : CompletionCoefficientAnchor B)
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))
  {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj
    (.mk anchor.base)) (hinj : Function.Injective ι.obj)

/-- Retain the exact original coefficient-indexed admission, evaluation
and selector telescope before specializing the coefficient category. -/
def BasedCompletionSelectorResult : Type _ :=
  type_of% (nativeBasedOriginalDiagramConditionalStrictTransport
    anchor familyV familyU tests J native ι fixed hinj)

/-- Compile the original joint family using the same native point, witnesses
and strictification through the two actual completion groupoids. -/
def basedCompletionSelectorApplication :
    BasedCompletionSelectorResult anchor familyV familyU tests J native ι fixed hinj :=
  nativeBasedOriginalDiagramConditionalStrictTransport
    anchor familyV familyU tests J native ι fixed hinj

end SHIGURE.ConstrainedChanges
end

/-! # Joint copying completion selectors over arbitrary schemes -/

universe u d hd x j hj k hk t ht
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Coefficients over a specified scheme consist of all structural scheme
maps to it, and all commuting triangles of schemes. -/
abbrev CopyingSchemeCoefficientsAt (X : Scheme.{u}) := Under (op X)

/-- The base is the identity scheme arrow and each structural arrow is
constructed by the initial object of the actual under category. -/
def copyingSchemeCompletionAnchor (X : Scheme.{u}) :
    CompletionCoefficientAnchor (CopyingSchemeCoefficientsAt X) :=
  completionCoefficientAnchorOfInitial (Under.mkIdInitial (X := op X))

/-- The structural coefficient arrow is exactly the original scheme
structure morphism in the opposite direction. -/
theorem copyingSchemeCompletionAnchor_arrow (X : Scheme.{u}) (Y : CopyingSchemeCoefficientsAt X) :
    (Under.forget (op X)).map ((copyingSchemeCompletionAnchor X).arrow Y) = Y.hom :=
  Under.mkIdInitial_to_right Y

/-- The opposite of the terminal scheme anchors the family on all schemes
and all scheme morphisms, with no affine condition on its coefficients. -/
def copyingAllSchemesCompletionAnchor : CompletionCoefficientAnchor Scheme.{u}ᵒᵖ :=
  completionCoefficientAnchorOfInitial (initialOpOfTerminal terminalIsTerminal)

section ActualCopying
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)

/-- For the joint restriction in Theorem 8.12, step 5, use the copying family determined by the
chosen interpretations and a closed context over schemes. -/
private def copyingJointSchemeFamily (V : D.ClosedContextFamily) :=
  D.copyingContextFamily V

variable {U V : D.ClosedContextFamily}
  {B : Type t} [Category.{ht} B] (anchor : CompletionCoefficientAnchor B)
  (tests : B ⥤ Scheme.{u}ᵒᵖ)

/-- This is the same reindexed native comparison consumed by the
original admitted completion family. -/
def copyingJointSchemeContext (inside : U ≤ V) :
    FamilyComparison
      (tests.toPseudoFunctor.comp (totalCoefficientFamily (copyingJointSchemeFamily D V)))
      (tests.toPseudoFunctor.comp (totalCoefficientFamily (copyingJointSchemeFamily D U))) :=
  FamilyComparison.baseReindex tests (copyingContextJointComparison D inside)

variable (inside : U ≤ V)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (tests.toPseudoFunctor.comp
    (totalCoefficientFamily (copyingJointSchemeFamily D V))).obj (.mk anchor.base))
  (hinj : Function.Injective ι.obj)

/-- Use the original scheme coefficient/context comparison before
transporting any admitted record, evaluation or selector. -/
def copyingBasedOriginalDiagramConditionalStrictTransport :
    BasedCompletionSelectorResult anchor
      (copyingJointSchemeFamily D V) (copyingJointSchemeFamily D U)
      tests J (copyingJointSchemeContext D tests inside) ι fixed hinj :=
  basedCompletionSelectorApplication anchor
    (copyingJointSchemeFamily D V) (copyingJointSchemeFamily D U)
    tests J (copyingJointSchemeContext D tests inside) ι fixed hinj

end ActualCopying

section SchemeCoefficients
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (hinj : Function.Injective ι.obj)

/-- The joint family over every scheme starts at the one original fixed
diagram at the terminal scheme and retains the same original H, V and χ. -/
def copyingAllSchemesOriginalDiagramConditionalStrictTransport
    (fixed : K ⥤ TotalCategory ((D.copyingContextFamily V).obj
      (.mk copyingAllSchemesCompletionAnchor.base))) :=
  copyingBasedOriginalDiagramConditionalStrictTransport D copyingAllSchemesCompletionAnchor
    (𝟭 Scheme.{u}ᵒᵖ) inside ι fixed hinj

/-- The joint family over every scheme above the given base X starts at
the original X-diagram and uses the same original H, V and χ. -/
def copyingOverSchemeOriginalDiagramConditionalStrictTransport (X : Scheme.{u})
    (fixed : K ⥤ TotalCategory ((D.copyingContextFamily V).obj (.mk (op X)))) :=
  copyingBasedOriginalDiagramConditionalStrictTransport D (copyingSchemeCompletionAnchor X)
    (Under.forget (op X)) inside ι fixed hinj

end SchemeCoefficients
universe a ha b hb c hc

/-- Reindexing leaves the original naturality cell at the mapped
coefficient arrow. Compare the positive orientations before specialization. -/
private theorem reindexedPositiveInterchange
    {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
    {F G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
    (tests : A ⥤ B) (H : FamilyComparison F G) {R S : A} (f : R ⟶ S) :
    HEq ((FamilyComparison.baseReindex tests H).naturality f).symm
      (H.naturality (tests.map f)).symm :=
  HEq.rfl

section NativeCopying
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)

variable {B : Type t} [Category.{ht} B] (tests : B ⥤ Scheme.{u}ᵒᵖ)

/-- The based completion compiler consumes the original scheme
comparison at exactly the mapped coefficient arrow. -/
theorem copyingBasedCompletionContext_naturality {R S : B} (f : R ⟶ S) :
    HEq ((copyingJointSchemeContext D tests inside).naturality f).symm
      ((copyingContextJointComparison D inside).naturality (tests.map f)).symm :=
  reindexedPositiveInterchange tests (copyingContextJointComparison D inside) f

/-- The original scheme comparison at that coefficient arrow has the
native positive copying coefficient/context interchange. Retain the
owning theorem's literal total-category equality. -/
theorem copyingBasedCompletionContext_interchange {R S : B} (f : R ⟶ S) :
    type_of% (copyingContextJointComparison_naturality D inside (tests.map f)) :=
  copyingContextJointComparison_naturality D inside (tests.map f)

end NativeCopying
end SHIGURE.ConstrainedChanges
end
