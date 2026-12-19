import Formal.SHIGURE.Part5.Transport.CompatibilityNames
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedPaste
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedMarks

/-!
# 構成14.10c　許容記録から独立な固定先と同定を制限する

## Implementation notes

固定部分上で選んだ理論の代表族を用いる。仮定は名前を付けた後の理論射の表示と導出の支持であり、
固定先の延長、全体の添字射、状態写像の制限や交換比較を含まない。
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
variable {K : Type v} [Category.{w} K] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
variable (D : SetTheory.ChosenInterpretations.{u} (Sides K))
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
open CategoryTheory.Functor
variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
  {P : Input k} (i : K ⥤ P.shape.Execution)
  {x : Admitted P R} {d : K ⥤ TotalCategory (polynomialTotalSemantics R)}
  (α : (Constraint.select P i R).obj x ≅ d)
  (h : (both α ⋙ byName R) ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) =
    original D)

/-- 元の固定同定の両側に法則名を付けた表示。 -/
def inputRow : Row R (original D) := present D (both α) h

/-- 表示に登録された同定は、両側の法則の名前を揃えると指定の同定そのものになる。 -/
theorem input_original :
    let e := presentIso D (both α) h
    α ≪≫ ((eqToIso (both_right α)).symm ≪≫ isoWhiskerLeft (side true) e) =
      ((eqToIso (both_left α)).symm ≪≫ isoWhiskerLeft (side false) e) ≪≫
        across (diagram (inputRow D i α h)) :=
  across_input α (presentIso D (both α) h)

/-- 設定14.9(2)。許容記録の係数変更による実際の固定同定の像を表す。 -/
theorem input_image (b : R →ₐ[k] S) :
    let F := totalFunctor b.toRingHom
    let e := presentIso D (both α) h
    HEq ((selectIso P i b).app x ≪≫ isoWhiskerRight α F) (isoWhiskerRight α F) ∧
    isoWhiskerRight α F ≪≫
      isoWhiskerRight ((eqToIso (both_right α)).symm ≪≫ isoWhiskerLeft (side true) e) F =
      isoWhiskerRight ((eqToIso (both_left α)).symm ≪≫ isoWhiskerLeft (side false) e) F ≪≫
        across (diagram (inputRow D i α h) ⋙ F) :=
  ⟨fixed_map P i α b, across_image α (presentIso D (both α) h) (totalFunctor b.toRingHom)⟩

/-- 設定14.9(4)。任意の固定先との同定について制限後の係数変更と係数変更後の制限を比較。 -/
theorem input_square (C : D.ClosedContextFamily) (b : R →ₐ[k] S) :
    let X := inputRow D i α h
    let e := rowIso (cut_change D b.toRingHom C X)
    across (diagram (changeRing b.toRingHom (cut D C X))) ≪≫
        isoWhiskerLeft (side true) e =
      isoWhiskerLeft (side false) e ≪≫ across (diagram (cut D C (changeRing b.toRingHom X))) :=
  across_natural (rowIso (cut_change D b.toRingHom C (inputRow D i α h)))

end SHIGURE.Transport.Constraint.Compatibility.Supported
