import Formal.SHIGURE.Part5.Transport.CompatibilityStrict

/-!
# 構成14.10c　標準比較による同定の移送

## Implementation notes

同定は標準比較に沿って両端を読み替えた関手像である。ここでは始点だけを読み替える場合と
両端を読み替える場合を同時に扱う。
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
variable {A B C : Type*} [Category A] [Category B] [Category C]

/-- 関手の標準比較の各成分も標準比較である。 -/
theorem component {F G : A ⥤ B} {i : F ≅ G}
    (e : ∃ h : F = G, i = eqToIso h) (x : A) :
    ∃ h : F.obj x = G.obj x, i.app x = eqToIso h := by
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨rfl,rfl⟩

/-- 端点を標準比較で戻しても実際の同定の作用は同じ。 -/
theorem conjugate {X Y Z W : A} (f : X ≅ Y) {i : Z ≅ X} {j : W ≅ Y}
    (a : ∃ p : Z = X, i = eqToIso p) (b : ∃ q : W = Y, j = eqToIso q) :
    HEq (i ≪≫ f ≪≫ j.symm) f := by
  obtain ⟨rfl,rfl⟩ := a
  obtain ⟨rfl,rfl⟩ := b
  exact heq_of_eq (by simp)

/-- 始点を標準比較で戻した同定も実際の関手像に一致する。 -/
theorem push {X Y Z : A} (f : X ≅ Y) {i : Z ≅ X}
    (a : ∃ p : Z = X, i = eqToIso p) : HEq (i ≪≫ f) f := by
  obtain ⟨rfl,rfl⟩ := a
  exact heq_of_eq (by simp)

/-- 同定を一段階で写すことと二段階で写すことの一致。 -/
theorem push_comp {X Y : A} (f : X ≅ Y) {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    (q : F ⋙ G = H) {Z : B} {L M : C} {i : Z ≅ F.obj X} {j : L ≅ G.obj Z}
    {l : M ≅ H.obj X} (a : ∃ p : Z = F.obj X, i = eqToIso p)
    (b : ∃ p : L = G.obj Z, j = eqToIso p) (c : ∃ p : M = H.obj X, l = eqToIso p) :
    HEq (j ≪≫ G.mapIso (i ≪≫ F.mapIso f)) (l ≪≫ H.mapIso f) := by
  subst H
  obtain ⟨rfl,rfl⟩ := a
  obtain ⟨rfl,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := c
  apply heq_of_eq
  simp
  rfl


end Compatibility
end SHIGURE.Transport.Constraint
