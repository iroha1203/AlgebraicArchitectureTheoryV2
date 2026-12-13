import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawPathEvaluation
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-! # The native coefficient nerve with all vertices supported at the original datum -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

/-- Every vertex of a native path carries support computed over the same original
coefficient ring and the same original retained datum. -/
def originalSupportedNerveAt (S : CommAlgCat.{u} k) (n : ℕ) : ObjectProperty
    (ChangeNerveGroupoid (TotalCategory (Specified.mixedSemantics (restrictedTheoryFunctor A U) S)) n) :=
  fun X => ∀ i : Fin (n + 1),
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names (X.of.obj i).base) (U.val (X.of.obj i).base) R raw).AdmitsBaseChange

/-- The existing native coefficient family preserves precisely this original
support criterion in all nerve degrees. -/
def originalSupportedNerveProperty (n : ℕ) : (originalAmbientNerveFamily A U n).ObjectProperty where
  prop S := originalSupportedNerveAt A U names R raw S.as n

/-- Closure under coefficient change for the nerve of Theorem 7.7 follows because each vertex tests
the same retained data over `R` before and after the change. -/
instance originalSupportedNerve_map (n : ℕ) :
    (originalSupportedNerveProperty A U names R raw n).IsClosedUnderMapObj where
  map_obj := by
    rintro ⟨S⟩ ⟨T⟩ X supported ⟨b⟩
    exact supported

/-- The inherited native unit, compositor, and coherence preserve the common
original support subcategory of every whole coefficient nerve. -/
def originalSupportedNerveFamily (n : ℕ) : Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat :=
  (originalSupportedNerveProperty A U names R raw n).fullsubcategory

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
