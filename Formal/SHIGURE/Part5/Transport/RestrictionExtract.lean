import Formal.SHIGURE.Part5.Transport.RestrictionLabel
import Formal.SHIGURE.Part5.Transport.ConstraintSelect

/-!
# 構成14.10c　行列への読み戻しと点の作用

## Implementation notes

意味図式から行列を抽出し再び実現した際の同定は同じ添字のファイバーの等式である。
したがって比較の添字も各点に対する作用も変化しない。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
namespace Restriction
variable [Algebra k R] [Algebra k S] [Algebra k U]

open Intertwining PolynomialIndexedNativeComparisons
variable (D : Input k)

/-- 第8章の係数抽出。 -/
def extract (R : Type u) [CommRing R] [Algebra k R] : Native D R ⥤ Record D R :=
  indexedSemanticExtraction (R := R) D.spec D.shape D.same D.original

variable {x y : Native D R}

/-- 実現して戻したときの、同じ添字での同定。 -/
def back (x : Native D R) : (realize D R).obj ((extract D R).obj x) ⟶ x :=
  eqToHom (indexedSemanticCandidate_object D.spec x)

/-- 同定は翻訳を変えない。 -/
theorem back_index (x : Native D R) : (back D x).index = 𝟙 x.1 :=
  indexedComparisonFiberEq_index D.spec D.shape D.same D.original x.2.toCandidate_toSemantic

/-- 同定は各原始座標で恒等である。 -/
theorem back_points (x : Native D R) (v : D.shape.Vertex) (K : Type u)
    [CommRing K] [Algebra R K] :
    indexedComparisonPointReadout D.spec D.shape D.same D.original (back D x) v K = id :=
  indexedComparisonFiberEq_chart D.spec D.shape D.same D.original x.2.toCandidate_toSemantic v K

/-- 抽出の自然性。 -/
theorem extract_back (a : x ⟶ y) :
    ((extract D R).map a).toNative ≫ back D y = back D x ≫ a :=
  (indexedSemanticExtractionIso D.spec D.shape D.same D.original).hom.naturality a

/-- 抽出された比較の添字。 -/
theorem extract_index (a : x ⟶ y) :
    (normalLabel D ((extract D R).map a)).arrow = a.index := by
  have h := congrArg (fun g : (realize D R).obj ((extract D R).obj x) ⟶ y => g.index)
    (extract_back D a)
  change (normalLabel D ((extract D R).map a)).arrow ≫ (back D y).index =
    (back D x).index ≫ a.index at h
  erw [back_index, back_index, Category.comp_id, Category.id_comp] at h
  exact h


/-- 抽出された比較行列は読み取った全ベクトルに同じ作用をする。 -/
theorem extract_points (a : x ⟶ y) (v : D.shape.Vertex) (K : Type u)
    [CommRing K] [Algebra R K] :
    act (normalLabel D ((extract D R).map a)) v K =
      indexedComparisonPointReadout D.spec D.shape D.same D.original a v K := by
  rw [act_normal]
  have h := congrArg (fun g : (realize D R).obj ((extract D R).obj x) ⟶ y =>
    indexedComparisonPointReadout D.spec D.shape D.same D.original g v K) (extract_back D a)
  have t := (indexedComparisonPointReadout_comp D.spec D.shape D.same D.original
    ((extract D R).map a).toNative (back D y) v K).symm.trans
    (h.trans (indexedComparisonPointReadout_comp D.spec D.shape D.same D.original
      (back D x) a v K))
  rw [back_points, back_points] at t
  exact t

end Restriction
end SHIGURE.Transport.Constraint
