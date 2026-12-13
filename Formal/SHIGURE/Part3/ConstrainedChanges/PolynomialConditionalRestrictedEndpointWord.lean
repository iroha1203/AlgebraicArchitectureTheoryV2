import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRestrictedWordRecords

/-! # Fixed-endpoint restriction of presented words

## Implementation notes

The word and its comparison are restricted by the specified syntax
functor, while the fixed identification is determined by the
comparison on the original diagram.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Category A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) {F : C ⥤ M} {a : M} (S : A ⥤ EndpointFiber F a)

local notation "records" => (S ⋙ CategoricalPullback.π₁ _ _)
local notation "words" => CategoricalPullback e.functor records
local notation "forgetW" => CategoricalPullback.π₂ e.functor records
local notation "readW" => CategoricalPullback.π₁ e.functor records

variable {P' C' M' : Type*} [Groupoid P'] [Groupoid C'] [Category M']
  (e' : P' ≌ C') (K : P ⥤ P') (L : C ⥤ C')
  (q : K ⋙ e'.functor ≅ e.functor ⋙ L)
  {F' : C' ⥤ M'} {b : M'} (R : A ⥤ EndpointFiber F' b)
  (read : R ⋙ CategoricalPullback.π₁ _ _ = S ⋙ CategoricalPullback.π₁ _ _ ⋙ L)

local notation "target" => (forgetW ⋙ R)
local notation "restrictW" => (readW ⋙ K)
local notation "cell" => restrictedWordRecords e S e' K L R q read

/-- Corollary 8.9. The restriction of the chosen word with
the transported external identification, before evaluation. -/
def restrictedEndpointWord :
    words ⥤ EndpointFiber (e'.functor ⋙ F') b :=
  liftSyntaxEndpoint e' F' b target restrictW cell

/-- The syntax component of the restricted fixed record uses
the same functor as in Theorem 8.6, also on comparisons. -/
theorem restrictedEndpointWord_syntax :
    restrictedEndpointWord e S e' K L q R read ⋙ CategoricalPullback.π₁ _ _ = restrictW :=
  rfl

/-- Corollary 8.9. The actual restricted word evaluates to the
specified restricted record in the full fixed-endpoint fiber. -/
def restrictedEndpointWordComparison :
    restrictedEndpointWord e S e' K L q R read ⋙ candidateEndpointComparison e' F' b ≅ target :=
  liftSyntaxEndpointComparison e' F' b target restrictW cell

end SHIGURE.ConstrainedChanges
