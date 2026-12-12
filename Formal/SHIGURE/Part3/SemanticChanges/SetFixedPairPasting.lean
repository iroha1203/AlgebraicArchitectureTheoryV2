import Formal.SHIGURE.Part3.SemanticChanges.SetFixedNamedPasting

/-! # The repeated context restriction of Theorem 7.6 for Set comparisons

## Implementation notes

The original comparison equivalence uses both fixed models. Retaining the
given names on each side is needed to type the intermediate comparison.
The two sets of names can differ, and each restriction may be proper.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair
open CategoryTheory SetTheory DeclarationContext NativeSetTotalConsumers LiteralMixed FixedPrimitiveChange

variable {K : Signature.{u}} {P Q : PrimitivePresentation.{u}}
  {U V W : DeclarationContext P} {X Y Z : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory} (D : Structure K)
  {a : Subsignature K (Selected.signature U)} {b : Subsignature K (Selected.signature V)}
  {c : Subsignature K (Selected.signature W)} {x : Subsignature K (Selected.signature X)}
  {y : Subsignature K (Selected.signature Y)} {z : Subsignature K (Selected.signature Z)}
  {s : RepresentativeSupported I U X} {t : RepresentativeSupported I V Y}
  {r : RepresentativeSupported I W Z}
  (small : a.val.ambientHom ≫ Theory.ofInterpretation s.restrictedInterpretation = x.val.ambientHom)
  (middle : b.val.ambientHom ≫ Theory.ofInterpretation t.restrictedInterpretation = y.val.ambientHom)
  (large : c.val.ambientHom ≫ Theory.ofInterpretation r.restrictedInterpretation = z.val.ambientHom)

/-- Theorem 7.6. Read the original pair square at the two prescribed names. -/
theorem namedPairSquare (h : U ≤ V) (k : X ≤ Y)
    (p : retainedContextNames h a = b) (q : retainedContextNames k x = y) :
    ClosedFixedTheory.pullback D (arrowOfPair b y t middle) ⋙ restrictNamed D h p =
      restrictNamed D k q ⋙ ClosedFixedTheory.pullback D (arrowOfPair a x s small) := by
  subst b
  subst y
  exact pair_square D h k a x s t small middle

/-- Theorem 7.6. Restricting along the identity inclusions on both
declarations induces the unit on all literal comparison models. -/
def pairUnit :=
  presentUnitOfEq (comparisonCoreEquivalence (arrowOfPair a x s small) D)
    (namedPairSquare D small small (le_refl U) (le_refl X)
      (retainedContextNames_id U a) (retainedContextNames_id X x))
    (restrictNamed_id D) (restrictNamed_id D)

/-- Theorem 7.6. Two successive supported restrictions agree with the
direct one on the literal groupoid, including independent comparisons. -/
def pairComposition (h : U ≤ V) (k : X ≤ Y) (h' : V ≤ W) (k' : Y ≤ Z)
    (p : retainedContextNames h a = b) (q : retainedContextNames k x = y)
    (p' : retainedContextNames h' b = c) (q' : retainedContextNames k' y = z) :=
  presentTowerOfEq (comparisonCoreEquivalence (arrowOfPair c z r large) D)
    (comparisonCoreEquivalence (arrowOfPair b y t middle) D)
    (comparisonCoreEquivalence (arrowOfPair a x s small) D)
    (namedPairSquare D middle large h' k' p' q')
    (namedPairSquare D small middle h k p q)
    (namedPairSquare D small large (h.trans h') (k.trans k') (namesTrans h h' p p') (namesTrans k k' q q'))
    (restrictNamed_comp D h h' p p') (restrictNamed_comp D k k' q q')

end SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair
