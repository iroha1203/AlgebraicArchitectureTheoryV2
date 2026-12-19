import Formal.SHIGURE.Part5.Transport.CompatibilityOriginMap
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialOmittedLawQuotientDistinction

/-!
# 構成14.10c　元の商だけが同じ場合に使えない同一視

## Implementation notes

第3部の法則を外す表示で、恒等と交換の同一視を支持する導出は存在しない。
各翻訳を個別に保持していても、対応に用いる同一視の支持が別に必要である。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open Restriction PolynomialIndexedNativeComparisons
variable {k : Type u} [CommRing k] [Algebra k R] {P : PolynomialDiagramSpec k}
open OmittedLawQuotient

/-- 第3部で選んだ恒等と交換の代表を必須名で読む。 -/
def cyclic (f : indexPoint ⟶ indexPoint) :
    Interpretation OmittedLawQuotient.presentation.theory OmittedLawQuotient.presentation.theory :=
  crossDiagramInterpretation (P := spec) (Q := spec)
    (a := Vertex.point) (b := Vertex.point) (representative f)

/-- 元の商では等しい二つの代表に、原始経路の照合に使う条件が成立しない場合。 -/
theorem lost_identification :
    (originalIndex.theory.toTheoryIndex.theory Vertex.point).map (𝟙 indexPoint) =
      (originalIndex.theory.toTheoryIndex.theory Vertex.point).map swapArrow ∧
    ¬ (cyclic (𝟙 indexPoint) = cyclic swapArrow ∨
      ∃ w : ComparisonWitness (P := OmittedLawQuotient.presentation)
        (Q := OmittedLawQuotient.presentation) (cyclic (𝟙 indexPoint)) (cyclic swapArrow),
        ComparisonSupported w keep keep) := by
  refine ⟨originalTheory_arrows_eq,?_⟩
  intro bad
  have e := supported_eq (cyclic swapArrow) (representative_kept (𝟙 indexPoint))
    (representative_kept swapArrow) bad
  apply retainedRepresentative_classes_ne
  exact Quotient.sound (crossSelectedEquation_equivalent keep keep
    ((Theory.ofInterpretation_eq_iff _ _).mp (congrArg (fun a => a.hom) e)))

end SHIGURE.Transport.Constraint.Compatibility.Supported
