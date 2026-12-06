import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomNullaryExamples
import Formal.SHIGURE.Part3.SemanticChanges.NativeTotalNerveConsumers

open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-! # Original natural polynomial data in the actual total semantics

The existing all-algebra `naturalChangeHomEquiv` generates each native state
from independent original polynomial data. Actual coefficient and context
transport retain the native χ and all natural-family components. Every nerve
length retains the original adjacent state, and the existing nullary zero/one
models supply both a whole actual total edge and a rejected native-Hom case.
Existing generic total comparisons, Segal and coherence APIs take this same
completed coefficient family directly.
-/

universe u j h
noncomputable section
namespace SHIGURE.SemanticChanges.NativePolynomialTotalConsumers

open CategoryTheory Opposite SHIGURE.PolynomialRealizations

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Use the completed actual coefficient-family row itself, without rebuilding its native coherence. -/
abbrev actualSemantics (C : D.ClosedContextFamily) (R : CommRingCat.{u}) : TheorySemantics J :=
  (ContextFamilies.chosenCoefficientFamily D C).obj ⟨R⟩

/-- Independent original indices, whole rank-and-model endpoints and all natural linear primitive data. -/
abbrev OriginalData (C : D.ClosedContextFamily) (R : CommRingCat.{u}) :=
  Σ i : J, Σ t : J, Σ v : i ⟶ t,
    Σ A : NaturalModels R (DeclarationContext.Selected.theory (C.val i)),
      Σ B : NaturalModels R (DeclarationContext.Selected.theory (C.val t)),
        NaturalLinearPrimitiveChange (C.property.representative v).restrictedInterpretation A.2 B.2

/-- The existing all-natural-Hom equivalence is transported along the completed native pullback equality. -/
def actualHomEquiv (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    {i t : J} (v : i ⟶ t)
    (A : NaturalModels R (DeclarationContext.Selected.theory (C.val i)))
    (B : NaturalModels R (DeclarationContext.Selected.theory (C.val t))) :
    NaturalLinearPrimitiveChange (C.property.representative v).restrictedInterpretation A.2 B.2 ≃
      (A ⟶ ((ContextFamilies.chosenCoefficientFamily D C).theoryPullback R v).obj B) :=
  (naturalChangeHomEquiv (R := R) (m := A.1) (n := B.1)
    (C.property.representative v).restrictedInterpretation A.2 B.2).trans
    (Equiv.cast (congrArg
      (fun L : NaturalModels R (DeclarationContext.Selected.theory (C.val t)) ⥤
          NaturalModels R (DeclarationContext.Selected.theory (C.val i)) => A ⟶ L.obj B)
      (ContextFamilies.chosenCoefficientFamily_theoryPullback D C R v).symm))

/-- Read the whole natural family only after the native target-model equality is fixed. -/
private theorem naturalHomFamily_heq (R : CommRingCat.{u}) {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {A B B' : NaturalModels R T} (sameTarget : B = B')
    (f : A ⟶ B) (g : A ⟶ B') (same : HEq f g) : HEq f.val g.val := by
  cases sameTarget
  cases eq_of_heq same
  rfl

/-- Native pullback transport retains the independently supplied whole all-algebra linear family. -/
theorem actualHomEquiv_family (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    {i t : J} (v : i ⟶ t)
    (A : NaturalModels R (DeclarationContext.Selected.theory (C.val i)))
    (B : NaturalModels R (DeclarationContext.Selected.theory (C.val t)))
    (H : NaturalLinearPrimitiveChange (C.property.representative v).restrictedInterpretation A.2 B.2) :
    ((actualHomEquiv D C R v A B).toFun H).val = H.val := by
  have whole : HEq ((actualHomEquiv D C R v A B).toFun H)
      ((naturalChangeHomEquiv (R := R) (m := A.1) (n := B.1)
        (C.property.representative v).restrictedInterpretation A.2 B.2).toFun H) :=
    cast_heq (congrArg
      (fun L : NaturalModels R (DeclarationContext.Selected.theory (C.val t)) ⥤
          NaturalModels R (DeclarationContext.Selected.theory (C.val i)) => A ⟶ L.obj B)
      (ContextFamilies.chosenCoefficientFamily_theoryPullback D C R v).symm) _
  have targets := Functor.congr_obj
    (ContextFamilies.chosenCoefficientFamily_theoryPullback D C R v) B
  have fields := naturalHomFamily_heq R targets _ _ whole
  have nativeFields := naturalChangeHomEquiv_val (R := R)
    (C.property.representative v).restrictedInterpretation A.2 B.2 H
  exact eq_of_heq (fields.trans (heq_of_eq nativeFields))

/-- Fix the actual family target before supplying the independent original raw state. -/
def originalState (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (X : OriginalData D C R) :
    X.2.2.2.1 ⟶ ((ContextFamilies.chosenCoefficientFamily D C).theoryPullback R X.2.2.1).obj
      X.2.2.2.2.1 :=
  (actualHomEquiv D C R X.2.2.1 X.2.2.2.1 X.2.2.2.2.1).toFun X.2.2.2.2.2

/-- Generate the actual original total edge using the completed all-natural-map correspondence. -/
def originalEdge (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (X : OriginalData D C R) :
    (⟨X.1, X.2.2.2.1⟩ : TotalCategory (actualSemantics D C R)) ⟶
      ⟨X.2.1, X.2.2.2.2.1⟩ :=
  ⟨X.2.2.1, originalState D C R X⟩

/-- Keep the two independently supplied endpoints in the actual total arrow. -/
def toArrow (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (X : OriginalData D C R) : Arrow (TotalCategory (actualSemantics D C R)) :=
  Arrow.mk (T := TotalCategory (actualSemantics D C R)) (originalEdge D C R X)

/-- Recover independent original models and their whole natural linear family from every actual arrow. -/
def ofArrow (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (a : Arrow (TotalCategory (actualSemantics D C R))) : OriginalData D C R :=
  ⟨a.left.base, a.right.base, a.hom.base, a.left.fiber, a.right.fiber,
    (actualHomEquiv D C R a.hom.base a.left.fiber a.right.fiber).invFun a.hom.fiber⟩

/-- Actual total recovery retains the complete original all-algebra state rather than only point evaluations. -/
theorem ofArrow_toArrow (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (X : OriginalData D C R) : ofArrow D C R (toArrow D C R X) = X := by
  rcases X with ⟨i, t, v, ⟨m, A⟩, ⟨n, B⟩, H⟩
  change (⟨i, t, v, ⟨m, A⟩, ⟨n, B⟩,
    (actualHomEquiv D C R v ⟨m, A⟩ ⟨n, B⟩).invFun
      ((actualHomEquiv D C R v ⟨m, A⟩ ⟨n, B⟩).toFun H)⟩ :
      OriginalData D C R) = _
  rw [(actualHomEquiv D C R v ⟨m, A⟩ ⟨n, B⟩).left_inv H]

/-- Every actual total arrow is recovered with its original independent endpoints and whole native map. -/
theorem toArrow_ofArrow (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (a : Arrow (TotalCategory (actualSemantics D C R))) :
    toArrow D C R (ofArrow D C R a) = a := by
  rcases a with ⟨⟨i, A⟩, ⟨t, B⟩, ⟨v, H⟩⟩
  change Arrow.mk (T := TotalCategory (actualSemantics D C R))
    (show (⟨i, A⟩ : TotalCategory (actualSemantics D C R)) ⟶ ⟨t, B⟩ from
      ⟨v, (actualHomEquiv D C R v A B).toFun
        ((actualHomEquiv D C R v A B).invFun H)⟩) = _
  rw [(actualHomEquiv D C R v A B).right_inv H]
  rfl

/-- The only new equivalence joins original polynomial primitive data to the existing total category. -/
def originalArrowEquiv (C : D.ClosedContextFamily) (R : CommRingCat.{u}) :
    OriginalData D C R ≃ Arrow (TotalCategory (actualSemantics D C R)) where
  toFun := toArrow D C R
  invFun := ofArrow D C R
  left_inv := ofArrow_toArrow D C R
  right_inv := toArrow_ofArrow D C R

/-- The actual total state retains the complete original family on every coefficient algebra. -/
theorem originalEdge_family (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (X : OriginalData D C R) : (originalEdge D C R X).fiber.val = X.2.2.2.2.2.val :=
  actualHomEquiv_family D C R X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2

/-- Independent original polynomial data are all actual total change objects, retaining both whole inverse laws. -/
def originalChangeObjectEquiv (C : D.ClosedContextFamily) (R : CommRingCat.{u}) :
    OriginalData D C R ≃ ChangeGroupoid (TotalCategory (actualSemantics D C R)) where
  toFun X := ⟨toArrow D C R X⟩
  invFun X := ofArrow D C R X.of
  left_inv := ofArrow_toArrow D C R
  right_inv X := by
    cases X with
    | mk a => exact congrArg Core.mk (toArrow_ofArrow D C R a)

/-- Reuse the actual change-groupoid comparisons on the independently supplied original data. -/
abbrev OriginalMixedGroupoid (C : D.ClosedContextFamily) (R : CommRingCat.{u}) :=
  InducedCategory (ChangeGroupoid (TotalCategory (actualSemantics D C R)))
    (originalChangeObjectEquiv D C R).toFun

/-- Mathlib's existing induced equivalence retains every original object and all complete comparisons. -/
def originalMixedEquivalence (C : D.ClosedContextFamily) (R : CommRingCat.{u}) :
    OriginalMixedGroupoid D C R ≌ ChangeGroupoid (TotalCategory (actualSemantics D C R)) :=
  Equivalence.induced (originalChangeObjectEquiv D C R)

/-- The existing general α/β and κ-square classifier supplies exactly all comparisons between original polynomial data. -/
def originalComparisonHomEquiv (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (X Y : OriginalMixedGroupoid D C R) :
    TotalComparison (actualSemantics D C R) (originalEdge D C R X) (originalEdge D C R Y) ≃ (X ⟶ Y) :=
  (totalComparisonChangeHomEquiv (actualSemantics D C R)
    (originalEdge D C R X) (originalEdge D C R Y)).trans
    (InducedCategory.homEquiv
      (D := ChangeGroupoid (TotalCategory (actualSemantics D C R)))
      (F := (originalChangeObjectEquiv D C R).toFun) (X := X) (Y := Y)).symm

universe cb cbh

/-- Use the same completed total transport expression before specializing either a row or an original edge. -/
private def totalTransport {K : Type cb} [Category.{cbh} K]
    (F : CoefficientTheoryFamily.{cb,j,cbh,h,u+1,u+1} K J)
    {R S : K} (b : R ⟶ S) : TotalCategory (F.obj ⟨R⟩) ⥤ TotalCategory (F.obj ⟨S⟩) :=
  Pseudofunctor.CoGrothendieck.map (F.map b.toLoc)

/-- Read the native state with the whole original edge opaque and the coefficient family still variable. -/
private theorem familyState {K : Type cb} [Category.{cbh} K]
    (F : CoefficientTheoryFamily.{cb,j,cbh,h,u+1,u+1} K J)
    {R S : K} (b : R ⟶ S) {A B : TotalCategory (F.obj ⟨R⟩)} (f : A ⟶ B) :
    HEq ((totalTransport F b).map f).fiber
      (@CategoryStruct.comp (F.fiber S A.base) (F.fiber S A.base).str.toCategoryStruct _ _ _
        ((F.coefficientChange b A.base).map f.fiber) ((F.interchange b f.base).hom.app B.fiber)) :=
  HEq.rfl

/-- The independently generated original edge has precisely its original index and its whole native state. -/
theorem originalEdge_literal (C : D.ClosedContextFamily) (R : CommRingCat.{u})
    (X : OriginalData D C R) :
    originalEdge D C R X =
      (show (⟨X.1, X.2.2.2.1⟩ : TotalCategory (actualSemantics D C R)) ⟶ ⟨X.2.1, X.2.2.2.2.1⟩ from
        ⟨X.2.2.1, (originalEdge D C R X).fiber⟩) := rfl

section Transport
/-- The actual native coefficient transformation acts on the original polynomial total category. -/
def coefficientTransport (C : D.ClosedContextFamily) {R S : CommRingCat.{u}} (b : R ⟶ S) :
    TotalCategory (actualSemantics D C R) ⥤ TotalCategory (actualSemantics D C S) :=
  totalTransport (ContextFamilies.chosenCoefficientFamily D C) b

/-- Read the entire native χ on the original whole arrow, with its stored source, index and target retained. -/
theorem coefficientTransport_state (C : D.ClosedContextFamily) {R S : CommRingCat.{u}} (b : R ⟶ S)
    (X : OriginalData D C R) :
    HEq ((coefficientTransport D C b).map (toArrow D C R X).hom).fiber
      (@CategoryStruct.comp ((ContextFamilies.chosenCoefficientFamily D C).fiber S
          (toArrow D C R X).left.base)
        ((ContextFamilies.chosenCoefficientFamily D C).fiber S
          (toArrow D C R X).left.base).str.toCategoryStruct _ _ _
        (((ContextFamilies.chosenCoefficientFamily D C).coefficientChange b
          (toArrow D C R X).left.base).map (toArrow D C R X).hom.fiber)
        (((ContextFamilies.chosenCoefficientFamily D C).interchange b
          (toArrow D C R X).hom.base).hom.app (toArrow D C R X).right.fiber)) :=
  familyState (ContextFamilies.chosenCoefficientFamily D C) b (toArrow D C R X).hom

/-- Before χ, coefficient change retains exactly the whole original family restricted to target algebras. -/
theorem coefficientTransport_family (C : D.ClosedContextFamily) {R S : CommRingCat.{u}} (b : R ⟶ S)
    (X : OriginalData D C R) :
    ((NaturalModels.coefficientChange (DeclarationContext.Selected.theory (C.val X.1)) b.hom).map
      (originalState D C R X)).val = X.2.2.2.2.2.val.semanticBaseChange b.hom :=
  congrArg
    (fun H : NaturalLinearStateFamily R (C.property.representative X.2.2.1).restrictedInterpretation.onSort
      X.2.2.2.1.1 X.2.2.2.2.1.1 => H.semanticBaseChange b.hom)
    (actualHomEquiv_family D C R X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2)

/-- Actual supported-context transport uses the completed native context family and every original map. -/
def contextTransport {C E : D.ClosedContextFamily} (inside : C ≤ E) (R : CommRingCat.{u}) :
    TotalCategory (actualSemantics D E R) ⥤ TotalCategory (actualSemantics D C R) :=
  totalTransport (ContextFamilies.chosenContextFamily D (R : Type u)) (homOfLE inside).op

/-- Context restriction returns independent original natural data via the already constructed actual equivalence. -/
def restrictedOriginal {C E : D.ClosedContextFamily} (inside : C ≤ E) (R : CommRingCat.{u})
    (X : OriginalData D E R) : OriginalData D C R :=
  ofArrow D C R ((contextTransport D inside R).mapArrow.obj (toArrow D E R X))

/-- Restriction retains the native χ and the complete original arrow in its stored source/index/target types. -/
theorem contextTransport_state {C E : D.ClosedContextFamily} (inside : C ≤ E) (R : CommRingCat.{u})
    (X : OriginalData D E R) :
    HEq ((contextTransport D inside R).map (toArrow D E R X).hom).fiber
      (@CategoryStruct.comp ((ContextFamilies.chosenContextFamily D (R : Type u)).fiber (op C)
          (toArrow D E R X).left.base)
        ((ContextFamilies.chosenContextFamily D (R : Type u)).fiber (op C)
          (toArrow D E R X).left.base).str.toCategoryStruct _ _ _
        (((ContextFamilies.chosenContextFamily D (R : Type u)).coefficientChange
          (homOfLE inside).op (toArrow D E R X).left.base).map (toArrow D E R X).hom.fiber)
        (((ContextFamilies.chosenContextFamily D (R : Type u)).interchange
          (homOfLE inside).op (toArrow D E R X).hom.base).hom.app (toArrow D E R X).right.fiber)) :=
  familyState (ContextFamilies.chosenContextFamily D (R : Type u)) (homOfLE inside).op
    (toArrow D E R X).hom

end Transport

section OriginalChains
variable (C : D.ClosedContextFamily) (R : CommRingCat.{u}) (n : ℕ)
  (indices : Fin (n + 1) → J)
  (models : ∀ i, NaturalModels R (DeclarationContext.Selected.theory (C.val (indices i))))
  (translations : ∀ i : Fin n, indices i.castSucc ⟶ indices i.succ)
  (states : ∀ i : Fin n, NaturalLinearPrimitiveChange
    (C.property.representative (translations i)).restrictedInterpretation
      (models i.castSucc).2 (models i.succ).2)

/-- Assemble each original edge from its independent endpoints and full all-algebra raw family. -/
def originalChainData (i : Fin n) : OriginalData D C R :=
  ⟨indices i.castSucc, indices i.succ, translations i, models i.castSucc, models i.succ, states i⟩

/-- Every finite length uses the existing native nerve with precisely the original polynomial edges. -/
def originalChain : ChangeNerveGroupoid (TotalCategory (actualSemantics D C R)) n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc
    (fun i => (⟨indices i, models i⟩ : TotalCategory (actualSemantics D C R)))
    (fun i => originalEdge D C R (originalChainData D C R n indices models translations states i))⟩

/-- Read the entire original adjacent arrow from the actual nerve before projecting its natural family. -/
theorem originalChain_adjacent (i : Fin n) :
    changeNerveEdge (originalChain D C R n indices models translations states)
      i.castSucc i.succ (by change i.val ≤ i.val + 1; exact Nat.le_succ i.val) =
      originalEdge D C R (originalChainData D C R n indices models translations states i) :=
  SHIGURE.SemanticChanges.NativeTotalNerveConsumers.nativeChain_adjacent
    (C := TotalCategory (actualSemantics D C R)) n
    (fun i => (⟨indices i, models i⟩ : TotalCategory (actualSemantics D C R)))
    (fun i => originalEdge D C R (originalChainData D C R n indices models translations states i)) i

end OriginalChains

namespace NullaryBoundary
open DegenerateModelExamples LinearHomNullaryExamples

/-- Bundle the existing rank-one semantic nullary endpoint without rebuilding any model or primitive. -/
def endpoint (S : Type) [CommRing S] (c : ℤ) : NaturalModels S nullaryTheory :=
  ⟨fun _ => 1, (nullaryModel ℤ c).baseChange (algebraMap ℤ S)⟩

/-- The existing original vocabulary enters the actual polynomial theory category. -/
def theoryIndex : PolynomialTheory.{0} := ⟨nullaryTheory, inferInstance, inferInstance⟩

/-- The original zero-ring raw family generates a lawful whole native polynomial map. -/
def positiveState : endpoint (ZMod 1) 0 ⟶
    (interpretationPullbackFunctor (R := ZMod 1) (Interpretation.identity nullaryTheory)).obj
      (endpoint (ZMod 1) 1) :=
  (naturalChangeHomEquiv (R := ZMod 1) (m := fun _ => 1) (n := fun _ => 1)
    (Interpretation.identity nullaryTheory)
    ((nullaryModel ℤ 0).baseChange (algebraMap ℤ (ZMod 1)))
    ((nullaryModel ℤ 1).baseChange (algebraMap ℤ (ZMod 1)))).toFun zeroRingChange

/-- The actual native map retains the same original raw all-algebra family and every shared-sort condition. -/
theorem positiveState_family : positiveState.val = zeroRingChange.val := rfl

/-- The original positive case is an edge in the completed all-theory polynomial total category. -/
def positiveArrow : Arrow (TotalCategory (PolynomialTheory.modelSemantics (ZMod 1)).toPseudoFunctor') :=
  Arrow.mk (T := TotalCategory (PolynomialTheory.modelSemantics (ZMod 1)).toPseudoFunctor')
    (show (⟨theoryIndex, endpoint (ZMod 1) 0⟩ :
        TotalCategory (PolynomialTheory.modelSemantics (ZMod 1)).toPseudoFunctor') ⟶
      ⟨theoryIndex, endpoint (ZMod 1) 1⟩ from
      ⟨ObjectProperty.homMk (Theory.ofInterpretation (Interpretation.identity nullaryTheory)), positiveState⟩)

/-- Over every nontrivial coefficient ring, the same original nullary equation rejects every native identity-translation map. -/
theorem negativeNativeHom (S : Type) [CommRing S] [Nontrivial S] :
    ¬ Nonempty (endpoint S 0 ⟶
      (interpretationPullbackFunctor (R := S) (Interpretation.identity nullaryTheory)).obj (endpoint S 1)) := by
  rintro ⟨f⟩
  exact no_naturalLinearPrimitiveChange S
    ⟨(naturalChangeHomEquiv (R := S) (m := fun _ => 1) (n := fun _ => 1)
      (Interpretation.identity nullaryTheory)
      ((nullaryModel ℤ 0).baseChange (algebraMap ℤ S))
      ((nullaryModel ℤ 1).baseChange (algebraMap ℤ S))).invFun f⟩

end NullaryBoundary

end SHIGURE.SemanticChanges.NativePolynomialTotalConsumers
