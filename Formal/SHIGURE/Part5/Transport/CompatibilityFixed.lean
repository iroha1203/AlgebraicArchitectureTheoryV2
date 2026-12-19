import Formal.SHIGURE.Part5.Transport.CompatibilityDiagram

/-!
# 構成14.10c　任意の固定部分図式の係数比較

## Implementation notes

許容記録を全実行図式として読んだ後に指定の部分を選んでも、同じ頂点の比較になる。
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
variable (D : Input k)

/-- 許容記録の全図式の輸送比較を貼り合わせにより同定する。 -/
theorem all_eq (b : R →ₐ[k] S) :
    ∃ h : (reading D b).admitted ⋙ Constraint.all D S = Constraint.all D R ⋙
      (CategoryTheory.Functor.whiskeringRight D.shape.Execution _ _).obj
        (totalFunctor b.toRingHom), allIso D b = eqToIso h := by
  obtain ⟨_,a⟩ := realization D b
  obtain ⟨_,c⟩ := diagrams_eq D b
  have x := right _ (diagrams D S) a
  have y := left _ (realize D R) c
  have z := paste _ _ x y
  have w := left _ (forget D R) z
  exact ⟨_,w⟩

/-- 任意の指定された部分図式における同定。 -/
theorem select_eq {K : Type*} [Category K] (i : K ⥤ D.shape.Execution) (b : R →ₐ[k] S) :
    ∃ h : (reading D b).admitted ⋙ Constraint.select D i S = Constraint.select D i R ⋙
      (CategoryTheory.Functor.whiskeringRight K _ _).obj (totalFunctor b.toRingHom),
      selectIso D i b = eqToIso h := by
  obtain ⟨_,a⟩ := all_eq D b
  have w := right _ ((CategoryTheory.Functor.whiskeringLeft K _ _).obj i) a
  exact ⟨_,w⟩


end Compatibility
end SHIGURE.Transport.Constraint
