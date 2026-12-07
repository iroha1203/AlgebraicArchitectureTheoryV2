import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTotalComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegalTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsTransport
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquareBasicExamples

/-! # Original native total changes in every nerve degree

Theorem 7.7's existing nerve is used on the actual total categories. Tensor
chains are constructed from independent original theory indices, native Law
models and raw primitive linear maps. All long-edge comparisons are read by
the already proved full theory/state comparison classifier.

Implementation notes: mathlib's existing composable-arrow constructor supplies
all long composites; no new path category or fullness premise is introduced.
The concrete Boolean example has a noninvertible edge, a nonidentity theory
and state comparison, and a negative assignment of the same endpoint data.
-/

universe u j h b hb w hw
noncomputable section
namespace SHIGURE.SemanticChanges.NativeTotalNerveConsumers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SHIGURE.ConstrainedChanges

section AllComparisons
variable {B : Type b} [Category.{hb} B] (F : TheorySemantics.{b,hb,w,hw} B)

/-- Every natural chain comparison supplies both independent theory/state isomorphisms and the original κ-square on each long edge. -/
def totalNerveLongComparison {n : ℕ} {X Y : ChangeNerveGroupoid (TotalCategory F) n}
    (f : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    TotalComparison F (changeNerveEdge X i l hil) (changeNerveEdge Y i l hil) :=
  TotalComparison.ofArrowIso
    (Arrow.isoMk (f.iso.app i) (f.iso.app l) (changeNerveEdge_comparison f i l hil).symm)

/-- Reconstructing any recovered long-edge comparison returns its entire original arrow isomorphism. -/
theorem totalNerveLongComparison_recovery {n : ℕ} {X Y : ChangeNerveGroupoid (TotalCategory F) n}
    (f : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    (totalNerveLongComparison F f i l hil).toArrowIso =
      Arrow.isoMk (f.iso.app i) (f.iso.app l) (changeNerveEdge_comparison f i l hil).symm :=
  TotalComparison.toArrowIso_ofArrowIso _


/-- The actual total nerve satisfies the full all-length Segal equivalence with its specified intermediate identification. -/
def totalNerveSegalEquivalence (n : ℕ) :
    ChangeNerveGroupoid (TotalCategory F) (n + 2) ≌ ChangeNervePair (TotalCategory F) n :=
  changeNerveSegalStep (TotalCategory F) n

/-- Every-degree native chains are equivalent to witnessed paths, with the original unit and counit on all comparisons. -/
def totalNervePathEquivalence (n : ℕ) :
    ChangeNerveGroupoid (TotalCategory F) n ≌ ChangeNervePaths (TotalCategory F) n :=
  changeNervePathsEquivalence (TotalCategory F) n

/-- Nerve evaluation is the same whole composite-change functor on every witnessed native path and every comparison. -/
theorem totalNerve_evaluation (n : ℕ) :
    generalPathToChangeNerve (TotalCategory F) (𝟭 (ChangeGroupoid (TotalCategory F))) n ⋙
        changeNerveLongEdge (TotalCategory F) n =
      generalPathEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n :=
  generalPathToChangeNerve_evaluate (TotalCategory F) (𝟭 (ChangeGroupoid (TotalCategory F))) n

/-- Concatenation uses the original native total H and specified middle iso, preserving whole composite evaluation. -/
theorem totalNerve_concat (n m : ℕ) :
    ∃ q : GeneralPathJoin (𝟭 (ChangeGroupoid (TotalCategory F))) n m ≌
        ChangeNervePaths (TotalCategory F) (n + m),
      Nonempty (q.functor ⋙ generalPathEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) (n + m) ≅
        generalJoinEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n m) :=
  generalPath_concat_equivalence (𝟭 (ChangeGroupoid (TotalCategory F))) n m

/-- Both actual empty-path units preserve evaluation and all original endpoint comparisons. -/
theorem totalNerve_units (n : ℕ) :
    (∃ q : GeneralPathJoin (𝟭 (ChangeGroupoid (TotalCategory F))) 0 n ≌ ChangeNervePaths (TotalCategory F) n,
      Nonempty (q.functor ⋙ generalPathEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n ≅
        generalJoinEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) 0 n)) ∧
    (∃ q : GeneralPathJoin (𝟭 (ChangeGroupoid (TotalCategory F))) n 0 ≌ ChangeNervePaths (TotalCategory F) n,
      Nonempty (q.functor ⋙ generalPathEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n ≅
        generalJoinEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n 0)) :=
  ⟨generalPath_left_unit (𝟭 (ChangeGroupoid (TotalCategory F))) n,
    generalPath_right_unit (𝟭 (ChangeGroupoid (TotalCategory F))) n⟩

/-- The actual associator commutes with full composite evaluation on all native changes and comparisons. -/
theorem totalNerve_associator (n m l : ℕ) :
    Nonempty (generalTripleLeftEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n m l ≅
      (generalPathAssociator (𝟭 (ChangeGroupoid (TotalCategory F))) n m l).functor ⋙
        generalTripleRightEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n m l) :=
  generalPath_associator_evaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n m l

/-- The unit/associator triangle retains the same original middle identifications in both complete functors. -/
theorem totalNerve_unit_associator (n m : ℕ) :
    (generalPathAssociator (𝟭 (ChangeGroupoid (TotalCategory F))) n 0 m).functor ⋙
        generalEraseMiddleZeroRight (𝟭 (ChangeGroupoid (TotalCategory F))) n m =
      generalEraseMiddleZeroLeft (𝟭 (ChangeGroupoid (TotalCategory F))) n m :=
  generalPath_middle_zero_triangle (𝟭 (ChangeGroupoid (TotalCategory F))) n m

variable (G : TheorySemantics.{b,hb,w,hw} B) (transport : TotalCategory F ⥤ TotalCategory G)

/-- Actual coefficient or supported-context transport preserves the full Segal equivalence on all chain comparisons. -/
def totalNerveTransport_segal (n : ℕ) :
    changeNerveMap transport (n + 2) ⋙ (changeNerveSegalStep (TotalCategory G) n).functor ≅
      (changeNerveSegalStep (TotalCategory F) n).functor ⋙ changeNervePairMap transport n :=
  changeNerveSegalStep_naturality transport n

/-- Native transport and whole path evaluation commute through the existing full comparison natural isomorphism. -/
theorem totalNerveTransport_evaluation (n : ℕ) :
    Nonempty (changeNervePathsMap transport n ⋙ generalPathEvaluate (𝟭 (ChangeGroupoid (TotalCategory G))) n ≅
      generalPathEvaluate (𝟭 (ChangeGroupoid (TotalCategory F))) n ⋙ mapChanges transport) :=
  changeNervePathsMap_evaluate transport n

end AllComparisons

/-- The existing composable-arrow constructor reads its original adjacent map in any category;
this API fixes the finite-index projection before a native realization mode is substituted. -/
theorem nativeChain_adjacent {C : Type w} [Category.{hw} C]
    (n : ℕ) (objects : Fin (n + 1) → C)
    (arrows : ∀ i : Fin n, objects i.castSucc ⟶ objects i.succ) (i : Fin n) :
    changeNerveEdge
      (⟨ComposableArrows.mkOfObjOfMapSucc objects arrows⟩ : ChangeNerveGroupoid C n)
      i.castSucc i.succ (by change i.val ≤ i.val + 1; exact Nat.le_succ i.val) = arrows i := by
  change (ComposableArrows.mkOfObjOfMapSucc objects arrows).map' i.val (i.val + 1) = arrows i
  exact ComposableArrows.mkOfObjOfMapSucc_map_succ objects arrows i.val i.isLt

section OriginalTensorChains
variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  (E : J ⥤ TensorTheory.Presentation k) (R : CommAlgCat.{u} k) (n : ℕ)
  (indices : Fin (n + 1) → J)
  (models : ∀ i, SHIGURE.SemanticChanges.TensorTheory.Models (E.obj (indices i)) R)
  (translations : ∀ i : Fin n, indices i.castSucc ⟶ indices i.succ)
  (maps : ∀ i : Fin n, TensorTheory.IndexedPrimitiveMap E R (translations i)
    (models i.castSucc) (models i.succ))

/-- Each original tensor edge retains the same shared endpoints, quotient translation and complete raw linear family. -/
def tensorOriginalEdge (i : Fin n) : TensorTheory.TotalMixedObject E R :=
  ⟨indices i.castSucc, indices i.succ, translations i, models i.castSucc, models i.succ, maps i⟩

/-- Construct every-degree actual nerve chains from independent original tensor data, allowing noninvertible H. -/
def tensorNativeChain : ChangeNerveGroupoid (TotalCategory (TensorTheory.mixedSemantics E R)) n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc
    (fun i => (⟨indices i, models i⟩ : TotalCategory (TensorTheory.mixedSemantics E R)))
    (fun i => (tensorOriginalEdge E R n indices models translations maps i).edge)⟩

/-- The original actual vertex model is retained at every nerve position. -/
theorem tensorNativeChain_vertex (i : Fin (n + 1)) :
    (tensorNativeChain E R n indices models translations maps).of.obj i =
      (⟨indices i, models i⟩ : TotalCategory (TensorTheory.mixedSemantics E R)) := rfl

/-- Every original whole adjacent H, not merely its carrier values, is read back from the actual nerve. -/
theorem tensorNativeChain_adjacent (i : Fin n) :
    changeNerveEdge (tensorNativeChain E R n indices models translations maps)
      i.castSucc i.succ (by change i.val ≤ i.val + 1; exact Nat.le_succ i.val) =
      (tensorOriginalEdge E R n indices models translations maps i).edge := by
  exact nativeChain_adjacent n
    (fun q : Fin (n + 1) => (⟨indices q, models q⟩ : TotalCategory (TensorTheory.mixedSemantics E R)))
    (fun q : Fin n => (tensorOriginalEdge E R n indices models translations maps q).edge) i

/-- Reading an adjacent arrow restores the original indices, both native models, and all primitive linear maps. -/
theorem tensorOriginalEdge_recovery (i : Fin n) :
    TensorTheory.TotalMixedObject.ofArrow
      (tensorOriginalEdge E R n indices models translations maps i).toArrow =
      tensorOriginalEdge E R n indices models translations maps i :=
  TensorTheory.TotalMixedObject.ofArrow_toArrow _

end OriginalTensorChains


section OriginalSpecifiedTensorChains
variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  (E : J ⥤ TensorTheory.Specified.Presentation k) (R : CommAlgCat.{u} k) (n : ℕ)
  (indices : Fin (n + 1) → J)
  (models : ∀ i, SHIGURE.SemanticChanges.TensorTheory.Specified.Models (E.obj (indices i)) R)
  (translations : ∀ i : Fin n, indices i.castSucc ⟶ indices i.succ)
  (maps : ∀ i : Fin n, TensorTheory.Specified.IndexedPrimitiveMap E R (translations i)
    (models i.castSucc) (models i.succ))

/-- Original specified-domain edges retain whole relation/domain submodules and all original partial values. -/
def specifiedTensorOriginalEdge (i : Fin n) : TensorTheory.Specified.TotalMixedObject E R :=
  ⟨indices i.castSucc, indices i.succ, translations i, models i.castSucc, models i.succ, maps i⟩

/-- All original specified-domain tensor H form actual nerve chains in every degree. -/
def specifiedTensorNativeChain :
    ChangeNerveGroupoid (TotalCategory (TensorTheory.Specified.mixedSemantics E R)) n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc
    (fun i => (⟨indices i, models i⟩ : TotalCategory (TensorTheory.Specified.mixedSemantics E R)))
    (fun i => (specifiedTensorOriginalEdge E R n indices models translations maps i).edge)⟩

/-- Every original whole linear/submodule H is the same adjacent arrow of the actual specified-domain nerve. -/
theorem specifiedTensorNativeChain_adjacent (i : Fin n) :
    changeNerveEdge (specifiedTensorNativeChain E R n indices models translations maps)
      i.castSucc i.succ (by change i.val ≤ i.val + 1; exact Nat.le_succ i.val) =
      (specifiedTensorOriginalEdge E R n indices models translations maps i).edge :=
  nativeChain_adjacent n
    (fun q => (⟨indices q, models q⟩ : TotalCategory (TensorTheory.Specified.mixedSemantics E R)))
    (fun q => (specifiedTensorOriginalEdge E R n indices models translations maps q).edge) i

end OriginalSpecifiedTensorChains

section OriginalSetChains
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  (U : D.ClosedContextFamily) (n : ℕ) (indices : Fin (n + 1) → J)
  (models : ∀ i, Model (DeclarationContext.Selected.theory (U.val (indices i))))
  (translations : ∀ i : Fin n, indices i.castSucc ⟶ indices i.succ)
  (maps : ∀ i : Fin n, PrimitiveModelMap (U.property.representative (translations i)).restrictedInterpretation
    (models i.castSucc) (models i.succ))

/-- The original permitted index and raw set carrier map give the accepted native mixed edge data. -/
def setOriginalEdge (i : Fin n) : NativeSetTotalConsumers.RawChange D U :=
  ⟨indices i.castSucc, indices i.succ, translations i, models i.castSucc, models i.succ, maps i⟩

/-- Actual selected set models and all original primitive-preserving H generate every nerve degree. -/
def setNativeChain : ChangeNerveGroupoid (TotalCategory (D.models U).toPseudoFunctor') n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc
    (fun i => (⟨indices i, models i⟩ : TotalCategory (D.models U).toPseudoFunctor'))
    (fun i => (NativeSetTotalConsumers.toArrow D U (setOriginalEdge D U n indices models translations maps i)).hom)⟩

/-- The actual nerve keeps the whole original set mixed edge, including its quotient index. -/
theorem setNativeChain_adjacent (i : Fin n) :
    changeNerveEdge (setNativeChain D U n indices models translations maps)
      i.castSucc i.succ (by change i.val ≤ i.val + 1; exact Nat.le_succ i.val) =
      (NativeSetTotalConsumers.toArrow D U (setOriginalEdge D U n indices models translations maps i)).hom :=
  nativeChain_adjacent n
    (fun q => (⟨indices q, models q⟩ : TotalCategory (D.models U).toPseudoFunctor'))
    (fun q => (NativeSetTotalConsumers.toArrow D U (setOriginalEdge D U n indices models translations maps q)).hom) i

/-- Reading a generated set edge restores both original models, the original index and the entire raw H. -/
theorem setOriginalEdge_recovery (i : Fin n) :
    NativeSetTotalConsumers.ofArrow D U
      (NativeSetTotalConsumers.toArrow D U (setOriginalEdge D U n indices models translations maps i)) =
      setOriginalEdge D U n indices models translations maps i :=
  NativeSetTotalConsumers.ofArrow_toArrow D U _

end OriginalSetChains

section ActualSetRestriction
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)

/-- The original supported declaration restriction acts on every native nerve object and all its comparisons. -/
def setNerveRestriction (n : ℕ) :
    ChangeNerveGroupoid (TotalCategory (D.models V).toPseudoFunctor') n ⥤
      ChangeNerveGroupoid (TotalCategory (D.models U).toPseudoFunctor') n :=
  changeNerveMap (D.contextModelRestriction inside) n

/-- Reading and restricting the entire original H agrees with the actual nerve long-edge restriction, including χ. -/
theorem setNerveRestriction_original_edge {n : ℕ}
    (X : ChangeNerveGroupoid (TotalCategory (D.models V).toPseudoFunctor') n)
    (i l : Fin (n + 1)) (hil : i ≤ l) :
    NativeSetTotalConsumers.toArrow D U
      (NativeSetTotalConsumers.restrict D inside
        (NativeSetTotalConsumers.ofArrow D V (Arrow.mk (changeNerveEdge X i l hil)))) =
      Arrow.mk (changeNerveEdge ((setNerveRestriction D inside n).obj X) i l hil) := by
  rw [NativeSetTotalConsumers.restrict_arrow, NativeSetTotalConsumers.toArrow_ofArrow]
  rfl

end ActualSetRestriction

section OriginalCopyingChains
variable (X : Scheme.{u}) (n : ℕ) (theories : Fin (n + 1) → Theory.{u})
  (models : ∀ i, CopyingTheory.Models (theories i) X)
  (translations : ∀ i : Fin n, Interpretation (theories i.castSucc) (theories i.succ))
  (maps : ∀ i : Fin n, CopyingTheory.PrimitiveModelMap (translations i) (models i.castSucc) (models i.succ))

/-- This is the actual completed-main copying semantics at the original coefficient scheme. -/
abbrev copyingNativeSemantics := (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor'

/-- Every original copying sheaf H gives a nerve chain, without importing an unverified mixed-copying consumer. -/
def copyingNativeChain : ChangeNerveGroupoid (TotalCategory (copyingNativeSemantics X)) n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc
    (fun i => (⟨theories i, models i⟩ : TotalCategory (copyingNativeSemantics X)))
    (fun i => ⟨Theory.ofInterpretation (translations i), (maps i).toModelHom⟩)⟩

/-- Every original whole primitive copying H is recovered as the same adjacent total nerve arrow. -/
theorem copyingNativeChain_adjacent (i : Fin n) :
    changeNerveEdge (copyingNativeChain X n theories models translations maps)
      i.castSucc i.succ (by change i.val ≤ i.val + 1; exact Nat.le_succ i.val) =
      (show (⟨theories i.castSucc, models i.castSucc⟩ : TotalCategory (copyingNativeSemantics X)) ⟶
        ⟨theories i.succ, models i.succ⟩ from
        ⟨Theory.ofInterpretation (translations i), (maps i).toModelHom⟩) :=
  nativeChain_adjacent (C := TotalCategory (copyingNativeSemantics X)) n
    (fun q => (⟨theories q, models q⟩ : TotalCategory (copyingNativeSemantics X)))
    (fun q : Fin n => Pseudofunctor.CoGrothendieck.Hom.mk
      (F := copyingNativeSemantics X)
      (X := ⟨theories q.castSucc, models q.castSucc⟩)
      (Y := ⟨theories q.succ, models q.succ⟩)
      (Theory.ofInterpretation (translations q)) (maps q).toModelHom) i

end OriginalCopyingChains

namespace OriginalSetExamples
open SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- The original noninvertible constant-false change is an actual degree-one total nerve object. -/
def falseChain : ChangeNerveGroupoid TotalModel 1 := ⟨ComposableArrows.mk₁ changeFalse⟩

/-- The independently chosen constant-true change is another object in the same actual nerve. -/
def trueChain : ChangeNerveGroupoid TotalModel 1 := ⟨ComposableArrows.mk₁ changeTrue⟩

/-- The same original nonidentity λ and state isomorphisms give an actual natural chain comparison. -/
def positiveComparison : falseChain ⟶ trueChain :=
  ⟨ComposableArrows.isoMk₁ comparisons.source.toIso comparisons.target.toIso
    ((comparisons.square_iff changeFalse changeTrue).1 positive_square).symm⟩

/-- Its actual source comparison retains the original nonidentity theory swap. -/
theorem positive_theory : (positiveComparison.iso.app 0).hom.base = theorySwap.hom := rfl

/-- Its state comparison negates the original Boolean point, independently of its theory component. -/
theorem positive_state : (positiveComparison.iso.app 0).hom.fiber.hom.onSort false false = true := rfl

/-- Nerve objects retain noninvertible ordinary arrows rather than replacing them by core arrows. -/
theorem original_edge_noninvertible : ¬ IsIso (changeNerveEdge falseChain 0 1 (by decide)) :=
  changeFalse_not_isIso

/-- The same valid endpoint isomorphisms do not define a nerve comparison when both original ordinary changes stay false. -/
theorem wrong_state_comparison :
    ¬ ∃ f : falseChain ⟶ falseChain,
      f.iso.app 0 = comparisons.source.toIso ∧ f.iso.app 1 = comparisons.target.toIso := by
  rintro ⟨f, left, right⟩
  have square := changeNerveEdge_comparison f 0 1 (by decide)
  change changeFalse ≫ (f.iso.app 1).hom = (f.iso.app 0).hom ≫ changeFalse at square
  rw [left, right] at square
  exact negative_state_square ((comparisons.square_iff changeFalse changeFalse).2 square.symm)

end OriginalSetExamples
end SHIGURE.SemanticChanges.NativeTotalNerveConsumers
