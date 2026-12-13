import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheorySemantics
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedSemanticObjects
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid

/-! # Changes of arbitrary Set theories with one common fixed vocabulary

The original theory-arrow index and the original independent endpoint models
remain in the raw objects. Only variable-sort maps are inputs. Their fixed
components are the prescribed identities, and their equations are those of
Construction 7.5. The actual total category is the CoGrothendieck category
of the existing fixed-model semantics. Its comparisons retain independently
varying source and target theory isomorphisms and their transported states.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory Opposite LiteralMixed

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)

/-- The prescribed fixed models and quotient pullbacks at the original allowed theory indices. -/
abbrev row : Jᵒᵖ ⥤ Cat.{u,u+1} := I.op ⋙ ClosedFixedTheory.fixedModelSemantics D

/-- The actual contravariant theory pseudofunctor on all prescribed fixed models. -/
abbrev semantics : TheorySemantics J := (row I D).toPseudoFunctor'

/-- Taking all closed fixed theories recovers the existing actual fixed theory semantics. -/
theorem semantics_identity :
    semantics (𝟭 (ClosedFixedTheory K)) D = ClosedFixedTheory.actualTheorySemantics D := rfl

/-- The original allowed interpretation axis and all independent primitive data of Construction 7.5. -/
abbrev RawChange :=
  Σ i : J, Σ k : J, Σ v : i ⟶ k, ComparisonData (I.map v) D

/-- The original allowed interpretation axis and the existing literal comparison models. -/
abbrev LiteralChange :=
  Σ i : J, Σ k : J, Σ v : i ⟶ k, ComparisonFixedModel (I.map v) D

/-- All actual literal mixed models and original primitive variable families present the same objects. -/
def literalRawEquiv : LiteralChange I D ≃ RawChange I D :=
  Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongrRight fun _ =>
    Equiv.sigmaCongrRight fun v => comparisonDataEquiv (I.map v) D

/-- Index semantic state data by both endpoints and their allowed theory arrow for the
total-category equivalence of Theorem 7.6. -/
private abbrev SemanticChange :=
  Σ i : J, Σ k : J, Σ v : i ⟶ k, SemanticComparisonData (I.map v) D

/-- Apply the fixed Hom equivalence at each chosen theory arrow and pair of models to recover the
state from Construction 7.5 in Theorem 7.6. -/
private def rawSemanticEquiv : RawChange I D ≃ SemanticChange I D :=
  Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongrRight fun _ =>
    Equiv.sigmaCongrRight fun v => Equiv.sigmaCongrRight fun A =>
      Equiv.sigmaCongrRight fun B => fixedHomEquiv (I.map v) D A B

/-- Assemble the two fixed models, index arrow and state into a total arrow and recover them by
projection for Theorem 7.6. -/
private def semanticArrowEquiv : SemanticChange I D ≃ Arrow (TotalCategory (semantics I D)) where
  toFun X := ⟨⟨X.1, X.2.2.2.1⟩, ⟨X.2.1, X.2.2.2.2.1⟩, ⟨X.2.2.1, X.2.2.2.2.2⟩⟩
  invFun Y := ⟨Y.left.base, Y.right.base, Y.hom.base, Y.left.fiber, Y.right.fiber, Y.hom.fiber⟩
  left_inv := by rintro ⟨i, k, v, A, B, g⟩; rfl
  right_inv := by rintro ⟨⟨i, A⟩, ⟨k, B⟩, ⟨v, g⟩⟩; rfl

/-- Object recovery for all original raw changes and all actual arrows between fixed-theory models. -/
def rawArrowEquiv : RawChange I D ≃ Arrow (TotalCategory (semantics I D)) :=
  (rawSemanticEquiv I D).trans (semanticArrowEquiv I D)

/-- The original literal objects reach all actual changes without selecting any representative as object data. -/
def literalArrowEquiv : LiteralChange I D ≃ Arrow (TotalCategory (semantics I D)) :=
  (literalRawEquiv I D).trans (rawArrowEquiv I D)

/-- Evaluate the primitive maps of Construction 7.5 as a total arrow for Theorem 7.6, using `I` for
allowed interpretations and `D` for the shared structure. -/
abbrev arrow (X : RawChange I D) : Arrow (TotalCategory (semantics I D)) :=
  rawArrowEquiv I D X

/-- Forward evaluation uses the exact original allowed index and the complete generated fixed state Hom. -/
theorem arrow_state (X : RawChange I D) :
    (arrow I D X).hom.fiber =
      fixedHomEquiv (I.map X.2.2.1) D X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 := rfl

/-- The state arrow acts as the prescribed identity on the one original fixed vocabulary. -/
theorem arrow_fixes (X : RawChange I D) :
    FixedModel.FixesCarriers (arrow I D X).left.fiber
      ((ClosedFixedTheory.pullback D (I.map X.2.2.1)).obj (arrow I D X).right.fiber)
      (FixedModel.Hom.modelHom (arrow I D X).hom.fiber) :=
  FixedModel.Hom.fixes (arrow I D X).hom.fiber

/-- The independent base and state components of a comparison. The base
isomorphisms lie in the original allowed index category, and their images
under `I` are the fixed-theory isomorphisms acting on the actual endpoint models. -/
abbrev ComparisonDataOf (X Y : RawChange I D) :=
  TotalComparisonData (semantics I D)
    (arrow I D X).left (arrow I D X).right (arrow I D Y).left (arrow I D Y).right

/-- The independent comparisons satisfying the actual theory square and κ-state square of Theorem 7.6. -/
abbrev Comparison (X Y : RawChange I D) :=
  TotalComparison (semantics I D) (arrow I D X).hom (arrow I D Y).hom

/-- The unrestricted fixed-theory row uses the actual original κ in the left comparison state. -/
theorem actualLeftState_eq
    {X₀ X₁ Y₀ Y₁ : TotalCategory (ClosedFixedTheory.actualTheorySemantics D)}
    (c : TotalComparisonData (ClosedFixedTheory.actualTheorySemantics D) X₀ X₁ Y₀ Y₁)
    (f : X₀ ⟶ X₁) :
    c.leftState f =
      f.fiber ≫ (ClosedFixedTheory.pullback D f.base).map c.target.stateIso.hom ≫
        (ClosedFixedTheory.kappa D f.base c.target.theoryIso.hom).hom.app Y₁.fiber := by
  change f.fiber ≫ (ClosedFixedTheory.pullback D f.base).map c.target.stateIso.hom ≫
    (Cat.Hom.toNatIso ((ClosedFixedTheory.actualTheorySemantics D).mapComp
      c.target.theoryIso.hom.op.toLoc f.base.op.toLoc)).inv.app Y₁.fiber = _
  rw [ClosedFixedTheory.actualTheorySemantics_composition]
  rfl

/-- The unrestricted fixed-theory row uses the other original κ in the right comparison state. -/
theorem actualRightState_eq
    {X₀ X₁ Y₀ Y₁ : TotalCategory (ClosedFixedTheory.actualTheorySemantics D)}
    (c : TotalComparisonData (ClosedFixedTheory.actualTheorySemantics D) X₀ X₁ Y₀ Y₁)
    (g : Y₀ ⟶ Y₁) :
    c.rightState g =
      c.source.stateIso.hom ≫ (ClosedFixedTheory.pullback D c.source.theoryIso.hom).map g.fiber ≫
        (ClosedFixedTheory.kappa D c.source.theoryIso.hom g.base).hom.app Y₁.fiber := by
  change c.source.stateIso.hom ≫ (ClosedFixedTheory.pullback D c.source.theoryIso.hom).map g.fiber ≫
    (Cat.Hom.toNatIso ((ClosedFixedTheory.actualTheorySemantics D).mapComp
      g.base.op.toLoc c.source.theoryIso.hom.op.toLoc)).inv.app Y₁.fiber = _
  rw [ClosedFixedTheory.actualTheorySemantics_composition]
  rfl

/-- The complete fixed-theory comparison, with arbitrary source and target theory isomorphisms. -/
def comparisonEquiv (X Y : RawChange I D) :
    Comparison I D X Y ≃
      ((⟨arrow I D X⟩ : ChangeGroupoid (TotalCategory (semantics I D))) ⟶ ⟨arrow I D Y⟩) :=
  totalComparisonChangeHomEquiv (semantics I D) _ _

/-- The category of raw objects uses the existing whole comparison laws in the actual change groupoid.

Implementation notes: `rawComparisonEquiv` identifies the independent
comparison data with the entire actual Hom. An induced groupoid carries
the actual identity, composition and inverse to those raw objects;
defining those operations on the comparison fields would require proving
those laws from the two comparison squares again. -/
abbrev RawGroupoid :=
  InducedCategory (ChangeGroupoid (TotalCategory (semantics I D)))
    (fun X : RawChange I D => ⟨arrow I D X⟩)

/-- Evaluation keeps the actual raw arrows and their entire change-groupoid comparisons. -/
def rawEvaluation : RawGroupoid I D ⥤ ChangeGroupoid (TotalCategory (semantics I D)) :=
  inducedFunctor _

/-- Recover every raw comparison from its two independent fixed-theory and
fixed-state components with their original comparison equations. -/
def rawComparisonEquiv (X Y : RawGroupoid I D) : Comparison I D X Y ≃ (X ⟶ Y) :=
  (comparisonEquiv I D X Y).trans
    (InducedCategory.homEquiv (F := fun Z : RawChange I D =>
      (⟨arrow I D Z⟩ : ChangeGroupoid (TotalCategory (semantics I D))))
      (X := X) (Y := Y)).symm

/-- Evaluating the raw comparison recovers the same whole semantic comparison. -/
theorem rawEvaluation_map_rawComparison (X Y : RawGroupoid I D) (g : Comparison I D X Y) :
    (rawEvaluation I D).map (rawComparisonEquiv I D X Y g) = comparisonEquiv I D X Y g := rfl

/-- For the Set case of Theorem 7.6, the induced groupoid makes evaluation fully faithful and
`rawArrowEquiv` supplies a preimage for each change over `I` with fixed data `D`. -/
instance : (rawEvaluation I D).IsEquivalence where
  faithful := (fullyFaithfulInducedFunctor _).faithful
  full := (fullyFaithfulInducedFunctor _).full
  essSurj := Functor.essSurj_of_surj (by
    rintro ⟨Y⟩
    refine ⟨(rawArrowEquiv I D).symm Y, ?_⟩
    exact congrArg Core.mk ((rawArrowEquiv I D).apply_symm_apply Y))

/-- Theorem 7.6 at all allowed theory indices, with one shared prescribed fixed structure. -/
def rawEquivalence : RawGroupoid I D ≌ ChangeGroupoid (TotalCategory (semantics I D)) :=
  (rawEvaluation I D).asEquivalence

end SHIGURE.SemanticChanges.NativeSetFixedTheory
