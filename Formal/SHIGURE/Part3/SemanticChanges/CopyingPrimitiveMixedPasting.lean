import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveCoefficientBetween

/-! # Theorem 7.6 on single copying interpretations and changes of scheme

## Implementation notes

Preserve the original four quotient triangles in the two contexts. Their
coefficient squares compare restrictions at the actual prescribed endpoints
without imposing literal equality of translation syntax.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange

open AlgebraicGeometry CategoryTheory SetTheory DeclarationContext FixedPrimitiveChange

variable {K : Signature.{u}} {X Y : Scheme.{u}ᵒᵖ}
   {A : SheafStructure K (Scheme.zariskiTopology.over X.unop)}
   {B : SheafStructure K (Scheme.zariskiTopology.over Y.unop)}

/-- Theorem 7.6. The two original scheme and context actions commute
on all primitive comparison squares between independent fixed models. -/
def primitiveCoefficientContext {P Q : PrimitivePresentation.{u}}
    {w : Interpretation P.theory Q.theory}
    {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (hU : U' ≤ U) (hV : V' ≤ V)
    (small : RepresentativeSupported w U' V') (large : RepresentativeSupported w U V)
    {l : Subsignature K (Selected.theory U).signature}
    {r : Subsignature K (Selected.theory V).signature}
    {l' : Subsignature K (Selected.theory U').signature}
    {r' : Subsignature K (Selected.theory V').signature}
    (upper : PreservesSharedTheoryTriangle (Theory.ofInterpretation large.restrictedInterpretation) l r)
    (lower : PreservesSharedTheoryTriangle (Theory.ofInterpretation small.restrictedInterpretation) l' r')
    (source : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation hU)) l' l)
    (target : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation hV)) r' r)
    (f : X ⟶ Y) (p : Copying.restrictStructure f.unop A = B) :=
  presentMixed
    (comparisonEquivalence upper A) (comparisonEquivalence lower A)
    (comparisonEquivalence upper B) (comparisonEquivalence lower B)
    (nativeTransportMixedOfEq
      (context_square_fixed A hU hV small large upper lower source target)
      (coefficientBetween_square lower f p) (coefficientBetween_square upper f p)
      (context_square_fixed B hU hV small large upper lower source target)
      (coefficientBetween_square source f p) (coefficientBetween_square target f p))

end SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange
