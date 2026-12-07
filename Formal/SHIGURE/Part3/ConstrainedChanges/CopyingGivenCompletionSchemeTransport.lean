import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveGivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport

/-! # Original copying completion selectors over arbitrary schemes -/

universe u d hd x j hj k hk c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SemanticChanges
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ TotalCategory ((D.copyingContextFamily V).obj (.mk R)))
  {C : Type c} [Groupoid.{hc} C]
  (raw : C ⥤ PrimitiveTotalCompletion ((D.copyingContextFamily V).obj (.mk R)) ι fixed)

/-- Use the original raw Copying completion reader at the specified scheme. -/
private def copyingSchemeOriginalRecords : C ⥤ DiagramCompletion ι fixed :=
  raw ⋙ Equivalence.functor
    (primitiveTotalDiagramEvaluationEquivalence ((D.copyingContextFamily V).obj (.mk R)) ι fixed)

/-- The actual scheme-level coefficient/context interchange transports the
same completion and all its fixed identifications and comparisons. -/
def copyingGivenCompletionSchemeInterchange :=
  Functor.isoWhiskerLeft (copyingSchemeOriginalRecords D ι fixed raw)
    (diagramCompletionPostcomposeIso ι fixed (copyingContextScalarChi D inside b))

variable {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (hinj : Function.Injective ι.obj) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Over every original scheme arrow, first change coefficients and then
restrict to the original supported context before regenerating the two
actual strict displays with their original selector. -/
def copyingGivenCompletionSchemeSelectorTransport :=
  givenCompletionSelectorTransport ι fixed
    (copyingSchemeOriginalRecords D ι fixed raw) hinj evaluation selector
    (totalCoefficientMap (D.copyingContextFamily V) b ⋙ D.copyingContextModelRestriction inside S)

end SHIGURE.ConstrainedChanges
end
