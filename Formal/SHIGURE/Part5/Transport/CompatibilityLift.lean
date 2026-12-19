import Formal.SHIGURE.Part5.Transport.CompatibilityAssemble

/-!
# 構成14.10c　全圏の射を指定した代表で読む

## Implementation notes

代表上の状態写像を取り出し、任意の係数代数上の作用を保存する。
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
variable {T U : PolynomialTheory.{u}} {A : NaturalModels R T.obj}
  {B : NaturalModels R U.obj}

/-- モデル間の実際の全圏の射を指定した代表で読む。 -/
def readChange (I : Interpretation T.obj U.obj)
    (g : (⟨T,A⟩ : TotalCategory (polynomialTotalSemantics R)) ⟶ ⟨U,B⟩)
    (h : g.base = ObjectProperty.homMk (Theory.ofInterpretation I)) :
    NaturalLinearPrimitiveChange I A.2 B.2 := by
  rcases g with ⟨b,a⟩
  change b = _ at h
  subst b
  exact (naturalChangeHomEquiv I A.2 B.2).symm a

/-- 読み出した状態写像は元の射と同じラベルと値を返す。 -/
theorem readChange_points (I : Interpretation T.obj U.obj)
    (g : (⟨T,A⟩ : TotalCategory (polynomialTotalSemantics R)) ⟶ ⟨U,B⟩)
    (h : g.base = ObjectProperty.homMk (Theory.ofInterpretation I))
    (L : Type u) [CommRing L] [Algebra R L] (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → L) :
    PolynomialIndexedPoints.map L g ⟨s,x⟩ =
      ⟨I.onSort s, (readChange I g h).val.app L s x⟩ := by
  rcases g with ⟨b,a⟩
  change b = _ at h
  subst b
  rfl

end SHIGURE.Transport.Constraint.Compatibility.Supported
