import Formal.SHIGURE.Part5.Transport.CompatibilityStrict

/-!
# 構成14.10c　標準比較と単位・合成の整合

## Implementation notes

各段階の比較が標準比較ならば、二段階の比較を貼り合わせて得る自然同型は直接の比較に一致する。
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
open CategoryTheory.Functor
variable {A B C D E F : Type*} [Category A] [Category B] [Category C]
  [Category D] [Category E] [Category F]

/-- 両側の単位を標準の同定で戻すと、比較は恒等となる。 -/
theorem unit {X : A ⥤ A} {Y : D ⥤ D} {P : A ⥤ D} {i : X ⋙ P ≅ P ⋙ Y}
    (p : X = 𝟭 A) (q : Y = 𝟭 D) (a : ∃ h : X ⋙ P = P ⋙ Y, i = eqToIso h) :
    i = eqToIso ((congrArg (fun Z => Z ⋙ P) p).trans
      (congrArg (fun Z => P ⋙ Z) q.symm)) := by
  exact unique _ a ⟨_,rfl⟩

/-- 二段階の係数変更の比較を貼り合わせ、意味側の合成を同定する。 -/
def via {X : A ⥤ B} {Y : B ⥤ C}
    {U : D ⥤ E} {V : E ⥤ F} {W : D ⥤ F} {P : A ⥤ D} {Q : B ⥤ E} {L : C ⥤ F}
    (i : X ⋙ Q ≅ P ⋙ U) (j : Y ⋙ L ≅ Q ⋙ V) (q : U ⋙ V = W) :
    (X ⋙ Y) ⋙ L ≅ P ⋙ W :=
  (isoWhiskerLeft X j ≪≫ isoWhiskerRight i V) ≪≫
    eqToIso (congrArg (fun T => P ⋙ T) q)

/-- 全ての比較に対し、係数変更の標準同定で両端を揃えた二段階の貼り合わせ。 -/
theorem tower {X : A ⥤ B} {Y : B ⥤ C} {Z : A ⥤ C}
    {U : D ⥤ E} {V : E ⥤ F} {W : D ⥤ F} {P : A ⥤ D} {Q : B ⥤ E} {L : C ⥤ F}
    {i : X ⋙ Q ≅ P ⋙ U} {j : Y ⋙ L ≅ Q ⋙ V} {l : Z ⋙ L ≅ P ⋙ W}
    (p : X ⋙ Y = Z) (q : U ⋙ V = W)
    (a : ∃ h : X ⋙ Q = P ⋙ U, i = eqToIso h)
    (b : ∃ h : Y ⋙ L = Q ⋙ V, j = eqToIso h)
    (c : ∃ h : Z ⋙ L = P ⋙ W, l = eqToIso h) :
    via i j q =
      eqToIso (congrArg (fun T => T ⋙ L) p) ≪≫ l := by
  obtain ⟨_,r⟩ := a
  obtain ⟨_,s⟩ := b
  obtain ⟨_,t⟩ := c
  have α := paste _ _ (left _ X s) (right _ V r)
  have β := paste _ _ α (show eqToIso (congrArg (fun T => P ⋙ T) q) =
    eqToIso (congrArg (fun T => P ⋙ T) q) from rfl)
  have γ := paste _ _ (show eqToIso (congrArg (fun T => T ⋙ L) p) =
    eqToIso (congrArg (fun T => T ⋙ L) p) from rfl) t
  exact β.trans γ.symm


end Compatibility
end SHIGURE.Transport.Constraint
