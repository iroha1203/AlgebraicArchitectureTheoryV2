import Formal.SHIGURE.Part5.Transport.CompatibilitySwapSupport

/-!
# 構成14.10c　除いた辺へ延長できない固定同定

## Implementation notes

両側に恒等翻訳の辺を加えてもとの二頂点を結ぶと、理論射の自然性が破れる。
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
open Reduct.Lines PolynomialSupportedTerminals.OmittedLawQuotient
namespace Swap
/-- 第一頂点では恒等、第二頂点でのみ交換になることを実際の同定の上で読む。 -/
theorem labels :
    Theory.sortMap ((across (diagram sample)).hom.app ⟨false⟩).base.hom true = true ∧
    Theory.sortMap ((across (diagram sample)).hom.app ⟨true⟩).base.hom true = false :=
  ⟨rfl, rfl⟩

/-- 両端を恒等翻訳で結んだ辺では、必要な自然性の正方形が成立しない。 -/
theorem no_extension :
    𝟙 ((original family).obj ((side false).obj ⟨false⟩)) ≫
      ((across (diagram sample)).hom.app ⟨true⟩).base ≠
      ((across (diagram sample)).hom.app ⟨false⟩).base ≫
        𝟙 ((original family).obj ((side true).obj ⟨true⟩)) := by
  intro h
  have e := (Category.id_comp ((across (diagram sample)).hom.app ⟨true⟩).base).symm.trans
    (h.trans (Category.comp_id ((across (diagram sample)).hom.app ⟨false⟩).base))
  exact Bool.false_ne_true (congrArg (fun f : (original family).obj ((side false).obj ⟨false⟩) ⟶
    (original family).obj ((side true).obj ⟨true⟩) => Theory.sortMap f.hom true) e)

end Swap
end SHIGURE.Transport.Constraint.Compatibility.Supported
