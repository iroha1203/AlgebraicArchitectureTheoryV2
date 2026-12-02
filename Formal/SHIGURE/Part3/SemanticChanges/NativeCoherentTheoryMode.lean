import Formal.SHIGURE.Part3.SemanticChanges.NativeSelectedOriginalPrograms
import Formal.SHIGURE.Part3.SemanticChanges.NativeCanonicalPrimitiveComparisons
import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveTheoryMode

/-!
# Native interpretations in the coherent theory mode

The representative of each theory arrow is evaluated in its target Part I
model. At a fixed sort map, every representative uses the same actual
assignment comparison. The original terms and formulas determine their
source stage graphs before comparison with the native pullback. Arbitrary endpoint reference isomorphisms are retained.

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

/-- Realize the representative through the native operations on terms and positive formulas.
The source profiles are assigned independently of the representative at a given sort map. -/
def realizedInterpretationData (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) :
    RealizedInterpretationData (signatureRealization P.theory sh.left)
      (signatureRealization Q.theory sh.right) (pullback i) i originalAlgebra
      (originalContexts P.theory Q.theory i.onSort) where
  carrier := carrierEq i
  pull_map := fun _ _ => rfl
  reference := sharedPullback closed w
  formed B := originalFormed B i
  guards B p := original_guards B i p
  computes B := original_computes B i

/-- All five original source graphs and predicates agree with their native Part I evaluations. -/
theorem realized_values (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) (B : Model Q.theory) :
    (realizedInterpretationData closed w).stages B = nativeStageData B i := original_stages_eq B i

/-- The descended diagram represents the same native source data on every generalized input. -/
theorem realized_target (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) (B : Model Q.theory) :
    (nativeStageData B i).Computes ((realizedInterpretationData closed w).target B) := by
  rw [← realized_values closed w B]
  exact (realizedInterpretationData closed w).target_computes B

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
def nativeTheoryModels : TheoryModels D where
  carrier := Cat.of (Type u)
  fixedModels := Model (signatureTheory D.fixedSignature)
  fixedRule := rule (signatureTheory D.fixedSignature)
  reference := M
  models k := Model (D.presentation k).theory
  rule k := NativeCartesian.rule (D.presentation k).theory
  operations _ B := originalAlgebra B
  sourceContexts i k σ B := originalContexts (D.presentation i).theory (D.presentation k).theory σ B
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
  restrict := restrict

end SHIGURE.SemanticChanges.NativeCartesian

end
