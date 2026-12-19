import Formal.SHIGURE.Part5.Transport.CompatibilityWritten
import Formal.SHIGURE.Part5.Transport.RestrictionPlan

/-!
# 構成14.10c　同じ原始翻訳の法則名による書き換え

## Implementation notes

選択された宣言の理論と選択方程式の理論を揃える。比較するのは制限前から指定された翻訳プログラムである。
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
/-- 理論を等式で同定して同じ翻訳を使う二つの解釈は、導出の代表によらず同じ射を与える。 -/
theorem same_program {A B C E : PolynomialTheory.{u}}
    (p : A = C) (q : B = E) (I : Interpretation A.obj B.obj) (H : Interpretation C.obj E.obj)
    (s : HEq I.onSort H.onSort) (t : HEq I.translation H.translation) :
    (ObjectProperty.homMk (Theory.ofInterpretation I) : A ⟶ B) =
      eqToHom p ≫ ObjectProperty.homMk (Theory.ofInterpretation H) ≫ eqToHom q.symm := by
  subst C E
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply ObjectProperty.hom_ext
  apply Quotient.sound
  have h := eq_of_heq s
  have e : h ▸ I.translation = H.translation := by
    exact eq_of_heq ((eqRec_heq (φ := Translation A.obj.signature B.obj.signature) h I.translation).trans t)
  exact Interpretation.Equivalent.of_translation h (by rw [e]; exact Translation.Equivalent.refl _)

/-- 選択した理論を明記する。 -/
def keptTheory {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel]
    [IsEmpty P.signature.Partial] (U : DeclarationContext P) : PolynomialTheory.{u} :=
  ⟨Selected.theory U, inferInstance, inferInstance⟩

/-- 保持した宣言と選択方程式は同じ法則を持つ。 -/
theorem kept_eq (A : Selection P) (v : P.shape.Vertex) :
    keptTheory (A.names v) = diagramPolynomialTheory A.spec v := by
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg (fun l => (⟨(Selected.signature (A.names v)),
    (Selected.theory (A.names v)).LawName,l⟩ : Theory))
    (funext fun l => (selectedEquation_toLaw (A.names v) l).symm)

end SHIGURE.Transport.Constraint.Compatibility.Supported
