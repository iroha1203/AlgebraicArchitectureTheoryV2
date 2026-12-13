import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionOriginalPoint

/-! # Acceptance and rejection in the native Copying selector -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport PrimitiveDiagramCoefficientContextExamples
open SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe a ha v hv

/-- For testing the comparison after Theorem 8.12, recover its source category at a given
coefficient directly from the domain pseudofunctor. -/
abbrev sourceFiber
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{ha,a}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    (_ : FamilyComparison F G) (S : Coefficients) : Type a :=
  F.obj (.mk S)

/-- The selected value is the same original observation of the copied relation. -/
def anchorEvaluation : endpoints.obj (.mk anchor.base) ⥤ Discrete Bool :=
  (evaluatedConstant (G := endpoints) relationValue).app anchor.base

/-- Each independent witness demands its own Boolean value. -/
def anchorSelector : Discrete Bool ⥤ Discrete Bool :=
  (nativeDiscreteJointMap (E := values) (E' := values)
    (fun _ x => x) (fun {_ _} _ _ => rfl)).app anchor.base

/-- At the identity test, the pullback in Construction 8.8, equation (8.1), matches the copied
relation value with the chosen discrete Boolean witness. -/
abbrev AnchorConditional := CategoricalPullback anchorEvaluation anchorSelector

/-- Use truth of the copied relation to pair the original based endpoint with its Boolean witness in
(8.1). -/
private def selectedOriginalEndpoint : AnchorConditional :=
  ⟨basedOriginalEndpoint, Discrete.mk true, eqToIso (congrArg Discrete.mk relationValue_true)⟩

/-- The witness belongs to the actual source of the mode's native comparison. -/
def actualSourcePositive : sourceFiber jointStrictFamily.1 anchor.base :=
  selectedOriginalEndpoint

/-- Read the original record and witness of that exact native comparison. -/
def readAnchorConditional (x : sourceFiber jointStrictFamily.1 anchor.base) : AnchorConditional :=
  x

/-- The actual mode rejects false on the same original admitted Copying record. -/
theorem actualSourceNegative :
    ¬ ∃ x : sourceFiber jointStrictFamily.1 anchor.base,
      (readAnchorConditional x).fst = basedOriginalEndpoint ∧
      (readAnchorConditional x).snd = Discrete.mk false := by
  rintro ⟨x, _same, rejected⟩
  let y := readAnchorConditional x
  have h : relationValue = y.snd.as := Discrete.eq_of_hom y.iso.hom
  have h' : relationValue = false := h.trans (congrArg Discrete.as rejected)
  exact Bool.noConfusion (relationValue_true.symm.trans h')

/-- Both original fixed marks select the same actual copied relation value. -/
def flippedAnchorConditional : AnchorConditional :=
  ⟨basedFlippedEndpoint, Discrete.mk true, eqToIso (congrArg Discrete.mk relationValue_true)⟩

/-- The original nonidentity Γ and the unchanged singleton Boolean witness occur together. -/
def anchorGamma : readAnchorConditional actualSourcePositive ⟶ flippedAnchorConditional :=
  ⟨basedOriginalGamma, 𝟙 _, by
    change (_ : Discrete.mk relationValue ⟶ Discrete.mk true) = _
    exact Subsingleton.elim _ _⟩

/-- Use the actual source category's bundled quiver before specializing a comparison. -/
abbrev sourceHom
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{ha,a}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    (comparison : FamilyComparison F G) (S : Coefficients)
    (x y : sourceFiber comparison S) : Type ha :=
  @Quiver.Hom (sourceFiber comparison S)
    (Cat.str (F.obj (.mk S))).toCategoryStruct.toQuiver x y

/-- The independently changed original fixed mark is admitted in the actual coefficient family. -/
def actualSourceFlipped : sourceFiber jointStrictFamily.1 anchor.base :=
  flippedAnchorConditional

/-- The comparison of both positive records belongs to the actual whole native family. -/
def actualSourceGamma :
    sourceHom jointStrictFamily.1 anchor.base actualSourcePositive actualSourceFlipped :=
  anchorGamma

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
