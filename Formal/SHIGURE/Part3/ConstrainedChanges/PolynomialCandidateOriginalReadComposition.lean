import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalReadCell
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalReadPair

/-! # Agreement with the original functor compositor

## Implementation notes

Pass from the groupoid inverse to the inverse in the original
natural isomorphism, with exactly the same endpoints.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

open Opposite NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (g : V ⟶ U)

local notation "GT" => independentLawfulGroupoid J T
local notation "GU" => independentLawfulGroupoid J U
local notation "GV" => independentLawfulGroupoid J V
local notation "pull" => originalIndependentPullback J
local notation "target" => restrictedComparisonFamily k I S
local notation "ambient" => comparisonFamily I S
local notation "total" => totalCoefficientFamily LocallyFreePolynomialModels.schemeCoefficientFamily
local notation "row" => originalExecution (same := same)
variable (D : Σ i, IndependentLawfulObjects (P := P) T i)

/-- For Theorem 8.6 replace the two computed terms by the
actual target comparison and the arrow of the source functor. -/
private theorem replaceTerms {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {a b : A} {c d : B} {q q' : c ⟶ d} (hq : q = q') {m m' : a ⟶ b} (hm : m = m')
    (p : F.obj a ⟶ c) (r : F.obj b ⟶ d)
    (h : p ≫ q' = F.map m' ≫ r) : p ≫ q = F.map m ≫ r := by
  subst q
  subst m
  exact h

/-- The original comparison in Theorem 8.6 is compatible with both
one-step comparisons for every marked object of Definition 8.5. -/
theorem originalRead_pair :
    letI := GT
    letI := GU
    letI := GV
    (originalReadSquare J (g ≫ f)).hom.app D ≫
        ((target).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((originalRead J).obj D) =
      (originalRead J).map ((originalPairIso J f g).inv.app D) ≫
        (originalReadSquare J g).hom.app ((pull f).obj D) ≫
        (originalReadMap g I S).map ((originalReadSquare J f).hom.app D) := by
  letI := GT
  letI := GU
  letI := GV
  have result := replaceTerms (originalRead (T := V) J) (originalRead_cell J f g D) (originalPairIso_inverse J f g D)
    ((originalReadSquare J (g ≫ f)).hom.app D)
    ((originalReadSquare J g).hom.app ((pull f).obj D) ≫
      (originalReadMap g I S).map ((originalReadSquare J f).hom.app D))
    (originalRead_pair_inv J f g D)
  exact result

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
