import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContextComparisons
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCanonicalPreservation

/-! # Preservation Laws at the original supported selected representatives

The raw data read back from a restricted actual state need no chosen
representative. The original context does specify a representative and
its support. This file connects the resulting raw data to the literal
generated Laws at exactly that restricted representative, and identifies
the retained formula path with the original larger selected translation.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory SetTheory DeclarationContext LiteralMixed

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J}

namespace NamedContext

variable (U : NamedContext S K) (D : Structure K)

/-- Use exactly the restricted original supported representative at the allowed index arrow. -/
abbrev supportedRepresentative {i k : J} (v : i ⟶ k) :
    Interpretation (U.theoryIndex.obj i).theory (U.theoryIndex.obj k).theory :=
  (U.ctx.property.representative v).restrictedInterpretation

/-- This representative belongs to the actual selected fixed theory quotient. -/
theorem supportedRepresentative_eq {i k : J} (v : i ⟶ k) :
    Theory.ofInterpretation (U.supportedRepresentative v) =
      ClosedFixedTheory.Hom.theoryHom (U.theoryIndex.map v) := rfl

/-- Original raw H satisfies every generated Law at the supported selected
translation itself, with the same independent source and target structures. -/
theorem supportedLaws (X : RawChange U.theoryIndex D) :
    (comparisonTheoryFor (U.theoryIndex.obj X.1) (U.theoryIndex.obj X.2.1)
      (U.theoryIndex.map X.2.2.1) (U.supportedRepresentative X.2.2.1)
        (U.supportedRepresentative_eq X.2.2.1)).Holds
      (assembleStructure (U.theoryIndex.map X.2.2.1) D X.2.2.2.source X.2.2.2.target X.2.2.2.maps) := by
  apply (comparisonTheoryFor_holds_iff_canonical (U.theoryIndex.map X.2.2.1) D
    X.2.2.2.source X.2.2.2.target X.2.2.2.maps (U.supportedRepresentative X.2.2.1)
    (U.supportedRepresentative_eq X.2.2.1)).2
  exact (comparisonTheory_holds_iff_primitivePreserves (U.theoryIndex.map X.2.2.1) D
    X.2.2.2.source X.2.2.2.target X.2.2.2.maps).2 X.2.2.2.preserves

/-- The selected comparison model retains the same entire raw carrier and interpretation data. -/
def supportedModel (X : RawChange U.theoryIndex D) :
    Model (comparisonTheoryFor (U.theoryIndex.obj X.1) (U.theoryIndex.obj X.2.1)
      (U.theoryIndex.map X.2.2.1) (U.supportedRepresentative X.2.2.1)
        (U.supportedRepresentative_eq X.2.2.1)) :=
  ⟨assembleStructure (U.theoryIndex.map X.2.2.1) D X.2.2.2.source X.2.2.2.target X.2.2.2.maps,
    U.supportedLaws D X⟩

/-- Every written preservation Law, including both partial branches, holds
at the selected original translated term or formula. -/
theorem supportedPreservationLaw (X : RawChange U.theoryIndex D)
    (p : PrimitiveLawIndex (U.theoryIndex.obj X.1).theory.signature) :
    (preservationLawFor (U.theoryIndex.map X.2.2.1) (U.supportedRepresentative X.2.2.1)
      (U.supportedRepresentative_eq X.2.2.1) p).Holds (U.supportedModel D X).obj :=
  (U.supportedModel D X).property (.inr p)

/-- Both restricted translation paths have the same original formula, with
its ordered context transported by the chosen supported representatives. -/
theorem retainedTranslatedFormula {V : NamedContext S K} (inside : U ≤ V)
    {i k : J} (v : i ⟶ k) {Γ : List (Selected.SortName (U.ctx.val i))}
    (p : Formula (Selected.signature (U.ctx.val i)) Γ) :
    HEq ((V.supportedRepresentative v).translation.formula
      ((Selected.namesOfLE (inside.choose i)).formula p))
      ((Selected.namesOfLE (inside.choose k)).formula
        ((U.supportedRepresentative v).translation.formula p)) :=
  (U.ctx.property.representative v).nested_formula_square (V.ctx.property.representative v)
    (inside.choose i) (inside.choose k) p

end NamedContext

namespace Retained

variable {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- The raw change transported by the actual total restriction has a
comparison model at the original selected representative of the retained context. -/
def restrictRawSupportedModel (X : RawChange R.large D) :=
  R.smallContext.supportedModel D (R.restrictRaw D X)

/-- Generated Laws of actual context readback use the original selected representative. -/
theorem restrictRawSupportedLaw (X : RawChange R.large D)
    (p : PrimitiveLawIndex (R.small.obj (R.restrictRaw D X).1).theory.signature) :
    (preservationLawFor (R.small.map (R.restrictRaw D X).2.2.1)
      (R.smallContext.supportedRepresentative (R.restrictRaw D X).2.2.1)
      (R.smallContext.supportedRepresentative_eq (R.restrictRaw D X).2.2.1) p).Holds
      (R.restrictRawSupportedModel D X).obj :=
  R.smallContext.supportedPreservationLaw D (R.restrictRaw D X) p

end Retained
end SHIGURE.SemanticChanges.NativeSetFixedTheory
