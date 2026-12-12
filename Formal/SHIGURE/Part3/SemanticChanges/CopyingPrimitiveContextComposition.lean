import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveCoefficientBetween

/-! # Context composition for the original shared copying endpoints

## Implementation notes

All triangles in Theorem 7.6 are triangles of quotient theory arrows.
Forgetting the fixed names is faithful and reflects object equality, so the
actual native restriction laws give equality on the fixed models as well.
Literal equality of formula representatives would exclude supported translations.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange
open AlgebraicGeometry CategoryTheory SetTheory DeclarationContext FixedPrimitiveChange

variable {K : Signature.{u}} {P : PrimitivePresentation.{u}} {X : Scheme.{u}}
    (A : SheafStructure K (Scheme.zariskiTopology.over X))
    {U V W : DeclarationContext P}
    {a : Subsignature K (Selected.theory U).signature}
    {b : Subsignature K (Selected.theory V).signature}
    {c : Subsignature K (Selected.theory W).signature}

/-- The unit comparison needs only the identity of the original quotient arrow. -/
theorem contextTriangle_id (a : Subsignature K (Selected.theory U).signature) :
    PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (le_refl U))) a a := by
  unfold PreservesSharedTheoryTriangle
  rw [contextInterpretation_id, Category.comp_id]

/-- Two supported inclusions retain the same shared theory triangle in the quotient. -/
theorem contextTriangle_comp {h : U ≤ V} {g : V ≤ W}
    (p : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation h)) a b)
    (q : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation g)) b c) :
    PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (h.trans g))) a c := by
  unfold PreservesSharedTheoryTriangle at *
  rw [contextInterpretation_comp g h, ← Category.assoc, p, q]

/-- Identity restriction on every original fixed copying model and map. -/
theorem contextPullback_id (a : Subsignature K (Selected.theory U).signature) :
    quotientPullback (contextTriangle_id (U := U) a) A = 𝟭 _ := by
  apply FixedCopyingModel.functor_eq_of_forget
  have h := (Theory.ofInterpretation_eq_iff (contextInterpretation (le_refl U))
    (Interpretation.identity (Selected.theory U))).mp (contextInterpretation_id U)
  exact congrArg (fun F => FixedCopyingModel.forget (S := Selected.theory U) (names := a) (data := A) ⋙ F)
    ((pullback_equivalent (B := X) _ _ h).trans (pullback_identity X))

/-- Two original copying restrictions compose even if only the quotient
identifies the composite translation with the direct one. -/
theorem contextPullback_comp {h : U ≤ V} {g : V ≤ W}
    (p : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation h)) a b)
    (q : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation g)) b c) :
    quotientPullback q A ⋙ quotientPullback p A = quotientPullback (contextTriangle_comp p q) A := by
  apply FixedCopyingModel.functor_eq_of_forget
  have e := (Theory.ofInterpretation_eq_iff (contextInterpretation (h.trans g))
    ((contextInterpretation g).comp (contextInterpretation h))).mp (contextInterpretation_comp g h)
  exact congrArg (fun F => FixedCopyingModel.forget (S := Selected.theory W) (names := c) (data := A) ⋙ F)
    ((pullback_composition (B := X) (contextInterpretation h) (contextInterpretation g)).trans
      (pullback_equivalent _ _ e).symm)

end SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange

namespace SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange
open AlgebraicGeometry CategoryTheory SetTheory DeclarationContext FixedPrimitiveChange

variable {K : Signature.{u}} {P Q : PrimitivePresentation.{u}} {X : Scheme.{u}}
    (A : SheafStructure K (Scheme.zariskiTopology.over X))
    {U V W : DeclarationContext P} {U' V' W' : DeclarationContext Q}
    {i : Interpretation P.theory Q.theory}
    {a : Subsignature K (Selected.theory U).signature}
    {b : Subsignature K (Selected.theory V).signature}
    {c : Subsignature K (Selected.theory W).signature}
    {a' : Subsignature K (Selected.theory U').signature}
    {b' : Subsignature K (Selected.theory V').signature}
    {c' : Subsignature K (Selected.theory W').signature}
    (s : RepresentativeSupported i U U') (t : RepresentativeSupported i V V')
    (r : RepresentativeSupported i W W')
    (small : PreservesSharedTheoryTriangle (Theory.ofInterpretation s.restrictedInterpretation) a a')
    (middle : PreservesSharedTheoryTriangle (Theory.ofInterpretation t.restrictedInterpretation) b b')
    (large : PreservesSharedTheoryTriangle (Theory.ofInterpretation r.restrictedInterpretation) c c')

/-- Theorem 7.6. Identity restriction lifts to the unit on the comparison
groupoid of the supported original copying translation. -/
def primitiveContextUnit :=
  presentUnitOfEq (comparisonEquivalence small A)
    (context_square_fixed A (le_refl U) (le_refl U') s s small small
      (contextTriangle_id a) (contextTriangle_id a'))
    (contextPullback_id A a) (contextPullback_id A a')

/-- Theorem 7.6. Two successive copying restrictions lift to the same
comparison as the direct one, without extending the chosen translation. -/
def primitiveContextComposition (h : U ≤ V) (g : V ≤ W) (h' : U' ≤ V') (g' : V' ≤ W')
    (p : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation h)) a b)
    (q : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation g)) b c)
    (p' : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation h')) a' b')
    (q' : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation g')) b' c') :=
  presentTowerOfEq (comparisonEquivalence large A) (comparisonEquivalence middle A)
    (comparisonEquivalence small A)
    (context_square_fixed A g g' t r large middle q q')
    (context_square_fixed A h h' s t middle small p p')
    (context_square_fixed A (h.trans g) (h'.trans g') s r large small
      (contextTriangle_comp p q) (contextTriangle_comp p' q'))
    (contextPullback_comp A p q) (contextPullback_comp A p' q')

end SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange
