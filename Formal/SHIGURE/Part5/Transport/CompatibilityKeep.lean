import Formal.SHIGURE.Part5.Transport.CompatibilityCut
import Formal.SHIGURE.Part5.Transport.CompatibilityFurther

/-!
# 構成14.10c　反復制限の各段での作用

## Implementation notes

ラベル付き点を一段前に戻すことで、合成を比較する際に状態射の内部を展開せずに済む。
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
open PolynomialIndexedPoints
variable (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
/-- 元の表示の制限での包含は全ての射の作用と可換である。 -/
theorem cut_keep (C : D.ClosedContextFamily)
    (X : Row R (original D)) {i j : J} (f : i ⟶ j)
    (L : Type u) [CommRing L] [Algebra R L] p :
    cutPoint D C X j L (PolynomialIndexedPoints.map L ((cut D C X).act f) p) =
      PolynomialIndexedPoints.map L (X.act f) (cutPoint D C X i L p) := by
  rcases p with ⟨s,x⟩
  exact (readChange_points (T := (original D).obj i) (U := (original D).obj j)
    (D.rep f) (X.act f) (X.over f) L
    s.val x).symm

/-- 追加の制限での包含は全ての射の作用と可換である。 -/
theorem further_keep {C E : D.ClosedContextFamily} (h : C ≤ E)
    (X : Row R (chosenTheory D E)) {i j : J} (f : i ⟶ j)
    (L : Type u) [CommRing L] [Algebra R L] p :
    furtherPoint D h X j L (PolynomialIndexedPoints.map L ((further D h X).act f) p) =
      PolynomialIndexedPoints.map L (X.act f) (furtherPoint D h X i L p) := by
  rcases p with ⟨s,x⟩
  exact (readChange_points (T := (chosenTheory D E).obj i) (U := (chosenTheory D E).obj j)
    (E.property.representative f).restrictedInterpretation (X.act f) (X.over f) L
    ((Selected.namesOfLE (h i)).onSort s) x).symm

end SHIGURE.Transport.Constraint.Compatibility.Supported
