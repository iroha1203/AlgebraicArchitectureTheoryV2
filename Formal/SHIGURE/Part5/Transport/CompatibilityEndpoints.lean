import Formal.SHIGURE.Part5.Transport.CompatibilityDiagram
import Formal.SHIGURE.Part5.Transport.CompatibilityArrow

/-!
# 構成14.10c　意味射と両端の係数比較

## Implementation notes

実現と辺の比較を貼り合わせ、許容部分の包含に沿って読み替えた比較と照合する。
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
open FinitePolynomialConditional
variable (D : Input k)

variable (e : D.shape.Edge) (b : R →ₐ[k] S)

/-- 始域を忘却関手から始まる合成として読む。 -/
theorem source :
    (reading D b).admitted ⋙ meaning D S e =
      forget D R ⋙ (send D b ⋙ realize D S) ⋙
        edgeReadout (R := S) D.spec D.shape D.same D.original e := rfl

/-- 終域を忘却関手から始まる合成として読む。 -/
theorem target :
    meaning D R e ⋙ mapChanges (totalFunctor b.toRingHom) =
      forget D R ⋙ realize D R ⋙ edgeReadout (R := R) D.spec D.shape D.same D.original e ⋙
        mapChanges (totalFunctor b.toRingHom) := rfl

/-- 比較成分と意味射の同定を同時に輸送する。 -/
private theorem of_cast {A B : Type*} [Category A] [Category B]
    {F G H K : A ⥤ B} {i : F ≅ G} {j : H ≅ K} {h : H = K}
    (a : F = H) (c : G = K) (p : HEq i j) (q : j = eqToIso h) :
    ∃ e : F = G, i = eqToIso e := by
  subst F G
  exact ⟨h,(eq_of_heq p).trans q⟩

/-- 許容記録上の意味射と両端の係数比較は標準比較である。 -/
theorem meaning_eq (e : D.shape.Edge) (b : R →ₐ[k] S) :
    ∃ h : (reading D b).admitted ⋙ meaning D S e =
      meaning D R e ⋙ mapChanges (totalFunctor b.toRingHom),
      endpoints D e b = eqToIso h := by
  obtain ⟨_,a⟩ := realization D b
  obtain ⟨_,c⟩ := edge D e b
  have x := right _ (edgeReadout (R := S) D.spec D.shape D.same D.original e) a
  have y := left _ (realize D R) c
  have z := paste _ _ x y
  have w := left _ (forget D R) z
  exact of_cast (source D e b) (target D e b) HEq.rfl w

end Compatibility
end SHIGURE.Transport.Constraint
