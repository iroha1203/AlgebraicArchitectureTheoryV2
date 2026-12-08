import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawNerve
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # Evaluate an original raw path in the actual native coefficient nerve -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

/-- The actual chosen ambient coefficient pseudofunctor on each whole nerve degree. -/
def originalAmbientNerveFamily (n : ℕ) : Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat :=
  changeNerveFamily (SHIGURE.ConstrainedChanges.NativeDecoratedTransport.totalCoefficientFamily
    (chosenFullCoefficientFamily A U)) n

/-- An original independent primitive path retains its full composite and comparisons
when evaluated in the ambient native coefficient nerve. -/
def originalRawAmbientNerveEvaluation (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      (originalAmbientNerveFamily A U n).obj ⟨R⟩ :=
  (FixedRetained.rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R raw n).functor ⋙
    changeNerveMap (FixedRetained.forgetTotal A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) R raw) n

/-- The ambient pseudofunctor map is the native coefficient image on the whole nerve. -/
theorem originalAmbientNerveFamily_map (n : ℕ) {S : CommAlgCat.{u} k} (b : R ⟶ S) :
    ((originalAmbientNerveFamily A U n).map b.toLoc).toFunctor =
      changeNerveMap (Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b) n :=
  rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
