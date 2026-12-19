import Formal.SHIGURE.Part5.Geometry.RootTransition
import Formal.SHIGURE.Part5.Geometry.RootProduct

/-!
# 構成16.8・D.7　多項式の係数の引き戻しと閉埋込み

## Implementation notes

部分族の整除を係数変更の前後で別々に求める。多項式の一致には各因子の一致だけが必要で、
既約性も根の相異も必要ない。閉埋込みはアフィン表示の引き戻しとして示す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A : Type u} [CommRing A] {B : Scheme.{u}} (t : B ⟶ Spec (.of A)) {P Q R : A[X]}

/-- 構成D.7 の部分族の包含は、整除により得たアフィン閉埋込みの引き戻し。 -/
theorem embed_square (r : Q ∣ P) :
    IsPullback (toModel t Q) (embed t r) (inclusion r) (toModel t P) := by
  apply IsPullback.of_bot _ (embed_model t r).symm (square t P)
  rw [inclusion_projection, embed_display]
  exact square t Q

/-- 構成16.8・D.7 の任意の基底上での部分族の閉埋込み。 -/
theorem closed_embed (r : Q ∣ P) : IsClosedImmersion (embed t r) :=
  MorphismProperty.of_isPullback (embed_square t r) (isClosedImmersion_inclusion r)

variable {A' : Type u} [CommRing A'] {S L : Type u} [Finite S]
  (b : A →+* A')

/-- 構成D.7 の有限積の係数変更。因子は同じ Source を用いて比較する。 -/
theorem product_map {p : L → S → A[X]} {q : L → S → A'[X]}
    (h : ∀ l s, (p l s).map b = q l s) (l : L) (V : Set S) :
    (product p l V).map b = product q l V := by
  classical
  letI := Fintype.ofFinite S
  rw [product_eq, product_eq, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun _ _ => h _ _

/-- 定理16.9 で読み出しの一致を多項式の係数変更に移す。 -/
theorem linear_map {a : L → S → A} {c : L → S → A'}
    (h : ∀ l s, b (a l s) = c l s) (l : L) (V : Set S) :
    (product (linear a) l V).map b = product (linear c) l V := by
  apply product_map
  intro l s
  change (X - C (a l s)).map b = X - C (c l s)
  rw [Polynomial.map_sub, map_X, map_C, h]

end SHIGURE.Diagnostic.RootFamily
