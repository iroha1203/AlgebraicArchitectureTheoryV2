import Formal.SHIGURE.Part5.Transport.ConstraintSelect

/-!
# 構成14.10c　成分の同定から標準比較を復元する

## Implementation notes

恒等・合成の比較を貼り合わせる際、各成分が対象の等式の与える同型であることを使う。
自然性により二経路は関手として等しく、その等式が比較の全成分を決める。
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

universe v w t
variable {A : Type u} {B : Type v} [Category.{w} A] [Category.{t} B]
  {F G : A ⥤ B} (i : F ≅ G) (obj : ∀ x, F.obj x = G.obj x)


/-- 関手を比較する自然同型は各対象の等式で指定できる。 -/
theorem strict_iso (e : ∀ x, i.hom.app x = eqToHom (obj x)) :
    i = eqToIso (Functor.ext_of_iso i obj e) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  rw [e, eqToIso.hom, eqToHom_app]

/-- 二つの標準比較を縦に合成しても標準比較になる。 -/
theorem paste {H : A ⥤ B} (j : G ≅ H) {h : F = G} {l : G = H}
    (a : i = eqToIso h) (b : j = eqToIso l) :
    i ≪≫ j = eqToIso (h.trans l) := by
  rw [a,b,eqToIso_trans]

/-- 右からの関手の作用は標準比較を保つ。 -/
theorem right {C : Type*} [Category C] (L : B ⥤ C)
    {h : F = G} (e : i = eqToIso h) :
    CategoryTheory.Functor.isoWhiskerRight i L =
      eqToIso (congrArg (fun X => X ⋙ L) h) := by
  subst G
  rw [e]
  simp

/-- 左からの関手の作用は標準比較を保つ。 -/
theorem left {C : Type*} [Category C] (L : C ⥤ A)
    {h : F = G} (e : i = eqToIso h) :
    CategoryTheory.Functor.isoWhiskerLeft L i =
      eqToIso (congrArg (fun X => L ⋙ X) h) := by
  subst G
  rw [e]
  simp

/-- 各成分で等式が存在すれば、関手の等式を選べる。 -/
theorem of_app (a : ∀ x, ∃ e : F.obj x = G.obj x, i.hom.app x = eqToHom e) :
    ∃ e : F = G, i = eqToIso e := by
  choose e w using a
  exact ⟨_,strict_iso i e w⟩

/-- 二つの経路が同一の関手を結ぶ標準比較ならば一致する。 -/
theorem unique {j : F ≅ G} (hi : ∃ e : F = G, i = eqToIso e)
    (hj : ∃ e : F = G, j = eqToIso e) : i = j := by
  obtain ⟨e,rfl⟩ := hi
  obtain ⟨d,rfl⟩ := hj
  rfl

end Compatibility
end SHIGURE.Transport.Constraint
