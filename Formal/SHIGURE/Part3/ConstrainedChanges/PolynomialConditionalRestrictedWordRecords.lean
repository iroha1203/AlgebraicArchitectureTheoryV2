import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointWord

/-! # The same restriction on all presentations

## Implementation notes

Whisker the comparison from Theorem 8.6 with the chosen word.
The resulting identification with the specified restricted record
uses the original presentation under the same locus functor.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Category A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) {F : C ⥤ M} {a : M} (S : A ⥤ EndpointFiber F a)

local notation "records" => (S ⋙ CategoricalPullback.π₁ _ _)
local notation "forgetW" => CategoricalPullback.π₂ e.functor records
local notation "readW" => CategoricalPullback.π₁ e.functor records

variable {P' C' M' : Type*} [Groupoid P'] [Groupoid C'] [Category M']
  (e' : P' ≌ C') (K : P ⥤ P') (L : C ⥤ C')
  {F' : C' ⥤ M'} {b : M'} (R : A ⥤ EndpointFiber F' b)

local notation "target" => (forgetW ⋙ R)
local notation "restrictW" => (readW ⋙ K)

/-- Before imposing the evaluation in Corollary 8.9, the fixed
source comparison is the chosen presentation isomorphism. -/
def endpointWordComparison :
    endpointWord e S ⋙ candidateEndpointComparison e F a ≅ forgetW ⋙ S :=
  liftSyntaxEndpointComparison e F a (forgetW ⋙ S) readW
    (NatIso.ofComponents (fun x => x.iso) (fun f => f.w))

/-- Corollary 8.9. On underlying records use the square of
Theorem 8.6 followed by the original presentation comparison. -/
def restrictedWordRecords (q : K ⋙ e'.functor ≅ e.functor ⋙ L)
    (read : R ⋙ CategoricalPullback.π₁ _ _ =
      S ⋙ CategoricalPullback.π₁ _ _ ⋙ L) :
    restrictW ⋙ e'.functor ≅ target ⋙ CategoricalPullback.π₁ _ _ :=
  let p : readW ⋙ e.functor ≅ forgetW ⋙ records :=
    NatIso.ofComponents (fun x => x.iso) (fun f => f.w)
  Functor.isoWhiskerLeft readW q ≪≫ Functor.isoWhiskerRight p L ≪≫
    Functor.isoWhiskerLeft forgetW (eqToIso read.symm)

end SHIGURE.ConstrainedChanges
