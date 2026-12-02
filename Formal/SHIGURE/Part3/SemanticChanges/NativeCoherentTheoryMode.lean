import Formal.SHIGURE.Part3.SemanticChanges.NativeIntrinsicProgramCharts
import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveTheoryMode

/-!
# Native interpretations in the coherent theory mode

The representative of each theory arrow is evaluated in its target Part I
model. All five primitive values descend along the native input comparison.
Every representative entering this target uses the same ordered singleton
coordinates. Arbitrary endpoint reference isomorphisms are retained.

A display of another semantic family needs only its fiber equivalences and
their natural comparison with these actual native pullback functors.
-/

open CategoryTheory

universe u j jh c

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCartesian

open CanonicalPrimitive

variable {P Q : PrimitivePresentation.{u}} {sh : SharedSignature P.signature Q.signature}
variable {i : Interpretation P.theory Q.theory}

/-- The actual native realization of one interpretation at every target
model, including the certified guard and the complete reference comparison. -/
def realizedInterpretationData (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) :
    RealizedInterpretationData (signatureRealization P.theory sh.left)
      (signatureRealization Q.theory sh.right) (pullback i) i :=
  .ofAligned (interpretationData closed w) orderedProgramChart

/-- All five projected values are the original native evaluation, including
the partial arrow on its original represented domain. -/
theorem realized_values (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) (B : Model Q.theory) :
    ((realizedInterpretationData closed w).programs B).values = (programRealization i B).values := rfl

/-- The native model has the same specified structural coordinates for every
incoming representative, independently of its source presentation. -/
theorem realized_structural (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) (B : Model Q.theory) :
    ((realizedInterpretationData closed w).programs B).structural = Intrinsic.testing (programInputPoints Q.theory) B := rfl

/-- The independently computed descended native diagram is the original
written diagram on all the source primitive profiles. -/
theorem realized_target (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) (B : Model Q.theory) :
    (realizedInterpretationData closed w).target B = (interpretationData closed w).target B := rfl

/-- The genuine equation readout recovers the complete native comparison
category over an arbitrary common reference model of the fixed vocabulary. -/
theorem realized_readout (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i)
    (M : (rule (signatureTheory sh.signature)).Category) :
    let I := realizedInterpretationData closed w
    (SharedPullback.readout I.reference I.target I.agreement M).IsEquivalence :=
  (realizedInterpretationData closed w).readout_equivalence M

variable {J : Type j} [Category.{jh} J] (D : TheoryPresentationData.{u,j,jh} J)
variable (M : (rule (signatureTheory D.fixedSignature)).Category)

/-- The native family over one common model. Its fibers include all native
structure maps commuting with the chosen whole-reference isomorphisms. -/
def nativeTheoryModels : TheoryModels.{j,jh,u,u,u+1,u+1,u,u+1,u+1,0,0} D where
  carrier := Cat.of (Type u)
  fixedModels := Model (signatureTheory D.fixedSignature)
  fixedRule := rule (signatureTheory D.fixedSignature)
  reference := M
  models k := Model (D.presentation k).theory
  rule k := NativeCartesian.rule (D.presentation k).theory
  structural k B := Intrinsic.testing (programInputPoints (D.presentation k).theory) B
  inputs k := (NativeCartesian.inputs (signatureTheory D.fixedSignature) (D.presentation k).theory
    (D.fixedNames k).val.onSort).toSupported
  reduct k := signatureRealization (D.presentation k).theory (D.fixedNames k).val

variable (W : D.DerivedFixedRepresentatives)

/-- Pull back a referenced endpoint by the actual native functor and the
two-sided derivations on the complete shared signature. -/
abbrev nativeReferencePull {a b : J} (f : a ⟶ b) :
    (nativeTheoryModels D M).Models b ⥤ (nativeTheoryModels D M).Models a :=
  ReferencedPrimitiveModel.lift (pullback (D.representative f))
    (sharedPullback (D.sharedNames_closed a b) (W f)).comparison M

/-- Display native coherent interpretations in any given theory semantics.
The two chart inputs only compare categories and actual pullback functors.
All program evaluations, fixed coordinates and the six equations come
from the native model and its chosen representative. -/
def theoryAction (F : TheorySemantics.{j,jh,c,u} J)
    (display : ∀ a, theoryFiber F a ≌ (nativeTheoryModels D M).Models a)
    (restrict : ∀ {a b : J} (f : a ⟶ b),
      theoryRestriction F f ⋙ (display a).functor ≅ (display b).functor ⋙ nativeReferencePull D M W f) :
    (nativeTheoryModels D M).Action F where
  display := display
  pull f := pullback (D.representative f)
  interpreted f := realizedInterpretationData (D.sharedNames_closed _ _) (W f)
  interpretedStructure _ _ := rfl
  restrict := restrict

end SHIGURE.SemanticChanges.NativeCartesian

end
