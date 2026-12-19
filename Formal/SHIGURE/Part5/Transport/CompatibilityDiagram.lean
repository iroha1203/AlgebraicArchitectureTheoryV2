import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedCoefficients

/-!
# 構成14.10c　全実行図式における係数変更の比較

## Implementation notes

第8章の係数変更の成分をそのまま用い、全実行経路と全ての比較射に自然な同定を得る。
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
open PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
variable (D : Input k) (b : R →ₐ[k] S)

/-- 行列から意味図式への実現は係数変更と厳密に可換で、指定された比較がその等式を与える。 -/
theorem realization :
    ∃ e : send D b ⋙ realize D S = realize D R ⋙ move D b, realizeIso D b = eqToIso e := by
  have h : ∃ e : realize D R ⋙ move D b = send D b ⋙ realize D S,
      (realizeIso D b).symm = eqToIso e := by
    apply of_app
    intro x
    exact ⟨indexedCoefficient_candidate_object D.spec b x,
      indexedCandidateCoefficientEvaluationIso_hom_app D.spec D.shape D.same D.original b x⟩
  obtain ⟨e,h⟩ := h
  exact ⟨e.symm,congrArg Iso.symm h⟩

/-- 各頂点の同定を合成した比較は実行圏上の図式の等式を与える。 -/
theorem execution (x : Native D R) :
    ∃ e : diagram D ((move D b).obj x) = diagram D x ⋙ totalFunctor b.toRingHom,
      diagramChange D b x = eqToIso e := by
  apply of_app
  intro v
  exact ⟨vertexEquality D.spec D.shape D.same b x v.as,rfl⟩

/-- 実行図式の比較の自然性から関手の等式を復元する。 -/
theorem diagrams_eq :
    ∃ e : move D b ⋙ diagrams D S = diagrams D R ⋙
      (CategoryTheory.Functor.whiskeringRight D.shape.Execution _ _).obj
        (totalFunctor b.toRingHom), diagramNatural D b = eqToIso e := by
  apply of_app
  intro x
  obtain ⟨e,h⟩ := execution D b x
  exact ⟨e,congrArg Iso.hom h⟩


end Compatibility
end SHIGURE.Transport.Constraint
