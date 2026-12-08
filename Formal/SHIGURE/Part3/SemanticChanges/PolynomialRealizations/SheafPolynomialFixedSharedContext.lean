import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedChangeTransportReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextRows
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeContexts

/-! # Original supported contexts of fixed shared polynomial changes

## Implementation notes

Construction 7.5 restricts the original supported theories and retains their
common named structure. The equality of total reduct functors supplies the
existing Mathlib fiber transport on both objects and arrows. Checking only
the restriction of shared objects would leave the comparison maps unaccounted
for.
-/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Identify the actual context action with the original ordinary row transformation. -/
private theorem ordinaryContextChange_eq {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (X : Scheme.{u}) :
    polynomialChosenModeContextChange D inside X =
      Pseudofunctor.CoGrothendieck.map (ordinaryChange (chosenContextRestriction D inside)) := by
  have same := ordinary_row_coefficient_change (chosenContextRows D X) (homOfLE inside).op
  exact congrArg (fun η => Pseudofunctor.CoGrothendieck.map η) same.symm

/-- The supported restriction and the shared reduct form the square used for fiber transport. -/
private theorem total_reduct_context {U V : NamedContext D K} (inside : U ≤ V) (X : Scheme.{u}) :
    totalReduct D V X ⋙ 𝟭 (SharedModels X K) =
      polynomialChosenModeContextChange D inside.choose X ⋙ totalReduct D U X := by
  rw [Functor.comp_id, ordinaryContextChange_eq D inside.choose X]
  symm
  exact (ordinaryTotalReduct_precompose (chosenContextRestriction D inside.choose)
    (reductTransformation D U X)).trans
      (congrArg (ordinaryTotalReduct (chosenModels D V.ctx X) (SharedModels X K))
        (context_reduct_transformation D inside X))

/-- Original supported declaration restriction keeps the identical shared model,
every retained primitive equation and the whole permitted change. -/
def restrictTotal {U V : NamedContext D K} (inside : U ≤ V) {data : SharedModels X K} :
    FixedTotal D V data ⥤ FixedTotal D U data :=
  transport (totalReduct D V X) (totalReduct D U X)
    (polynomialChosenModeContextChange D inside.choose X) (𝟭 _)
    (total_reduct_context D inside X) data

/-- Forget the strict fiber condition after the original supported restriction. -/
def restrictTotal_forget_eq {U V : NamedContext D K} (inside : U ≤ V)
    (data : SharedModels X K) :=
  transport_forget (totalReduct D V X) (totalReduct D U X)
    (polynomialChosenModeContextChange D inside.choose X) (𝟭 _)
    (total_reduct_context D inside X) data

/-- Original supported restriction acts on the entire fixed change groupoid. -/
def restrictChanges {U V : NamedContext D K} (inside : U ≤ V) {data : SharedModels X K} :
    ChangeGroupoid (FixedTotal D V data) ⥤ ChangeGroupoid (FixedTotal D U data) :=
  mapChanges (restrictTotal D inside)

/-- Evaluation on both complete endpoints and every comparison is the original context action. -/
def restrictChanges_forget {U V : NamedContext D K} (inside : U ≤ V) {data : SharedModels X K} :=
  transportChanges_forget (totalReduct D V X) (totalReduct D U X)
    (polynomialChosenModeContextChange D inside.choose X) (𝟭 _)
    (total_reduct_context D inside X) data

/-- Reading the actual supported (restrictChanges) in the ambient changes
commutes with the original context action on all endpoints and comparisons. -/
def restrictChangesForgetIso {U V : NamedContext D K} (inside : U ≤ V)
    {data : SharedModels X K} :
    restrictChanges D (data := data) inside ⋙
        mapChanges (Functor.Fiber.fiberInclusion (p := totalReduct D U X) (S := data)) ≅
      mapChanges (Functor.Fiber.fiberInclusion (p := totalReduct D V X) (S := data)) ⋙
        mapChanges (polynomialChosenModeContextChange D inside.choose X) :=
  restrictChanges_forget D inside (data := data)

end SHIGURE.PolynomialRealizations.FixedShared
