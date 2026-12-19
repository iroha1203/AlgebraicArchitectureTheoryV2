import Formal.SHIGURE.Part5.Transport.ReductMatches

/-!
# 構成14.10c　二つの生記録の亜群の制限関手

## Implementation notes

全ての構造比較の制限と、逆元欄を含む比較の制限は同じ行列を使う。
どちらも恒等と積を成分ごとに保つ。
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
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {D : Input k} (C : Plan D)

/-- 逆元を含む許容性の判定を用いずに全ての構造比較を制限する。 -/
def restrictAll (h : Coherent (original C) R) (g : Coherent (selected C) R) :
    letI := allGroupoid h
    letI := allGroupoid g
    Raw D R ⥤ Raw (smaller C) R := by
  letI := allGroupoid h
  letI := allGroupoid g
  exact {
    obj := rawSelect C
    map f := ⟨_,structural C f.property⟩
    map_id x := Subtype.ext (labelSelect_identity C x.index)
    map_comp f l := Subtype.ext (labelSelect_trans C f.val l.val) }

/-- 設定14.9(4) での逆元欄を伴う生記録の制限関手。 -/
def restrictRaw (h : Coherent (original C) R) (g : Coherent (selected C) R)
    (hi : ∀ {A : Type u} [CommRing A] [Algebra k A] {a b : Raw (smaller C) A}
      {l : Label (smaller C) A a.index b.index}, Matches (selected C) a b l → units a → units b →
        (valid (smaller C) a ↔ valid (smaller C) b)) :
    letI := rawGroupoid D (original C) h
    letI := rawGroupoid (smaller C) (selected C) g
    Raw D R ⥤ Raw (smaller C) R := by
  letI := rawGroupoid D (original C) h
  letI := rawGroupoid (smaller C) (selected C) g
  exact {
    obj := rawSelect C
    map f := ⟨_,qualified_select C hi f.property⟩
    map_id x := Subtype.ext (labelSelect_identity C x.index)
    map_comp f l := Subtype.ext (labelSelect_trans C f.val l.val) }

omit [Algebra k R] in
/-- 同じ端点への二つの移送に沿う射は含まれる行列と翻訳で決まる。 -/
theorem comparison_heq {P : ∀ x y : Raw D R, Label D R x.index y.index → Prop}
    {x x' y y' : Raw D R} (hx : x = x') (hy : y = y')
    {f : {l // P x y l}} {g : {l // P x' y' l}} (e : HEq f.val g.val) : HEq f g := by
  subst x' y'
  exact heq_of_eq (Subtype.ext (eq_of_heq e))

end Reduct
end SHIGURE.Transport.Constraint
