import Formal.SHIGURE.Part5.Geometry.RootSystem

/-!
# 構成16.8・D.7　支持上の因子の積

## Implementation notes

同じ値を持つ Source が合流しても、因子はすべて一回ずつ用いる。
支持を集合として保持して、部分族の添字の埋め込みが包含から直接得られるようにする。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A : Type u} [CommRing A] {B : Scheme.{u}} {S L : Type u} [Finite S]
open scoped Classical
attribute [local instance] Fintype.ofFinite

/-- 構成D.7 の根多項式。各因子を一次式にすると構成16.8 の積になる。 -/
def product (p : L → S → A[X]) (l : L) (V : Set S) : A[X] :=
  ∏ s : V, p l s

/-- 構成D.7 の有限積の表示。 -/
theorem product_eq (p : L → S → A[X]) (l : L) (V : Set S) :
    product p l V = ∏ s : V, p l s := rfl

/-- 構成D.7 の多項式がモニックとなる条件。各因子のモニック性だけを使う。 -/
theorem product_monic {p : L → S → A[X]} (hp : ∀ l s, (p l s).Monic) (l : L) (V : Set S) :
    (product p l V).Monic :=
  monic_prod_of_monic _ _ fun s _ => hp l s

/-- 構成D.7 の支持の包含による整除。有限性を使って部分積と比較する。 -/
theorem product_dvd (p : L → S → A[X]) (l : L) {V W : Set S} (e : V ⊆ W) :
    product p l V ∣ product p l W := by
  let i : V ↪ W := ⟨Set.inclusion e, Set.inclusion_injective e⟩
  simpa only [product_eq, Finset.prod_map, i, Function.Embedding.coeFn_mk, Set.inclusion] using
    Finset.prod_dvd_prod_of_subset (Finset.univ.map i) Finset.univ
      (fun s : W => p l s) (Finset.subset_univ _)

/-- 構成16.8 の一次因子。正則読み出しを係数環の元で与える。 -/
def linear (a : L → S → A) (l : L) (s : S) := X - C (a l s)

omit [Finite S] in
/-- 構成16.8 の一次因子はモニック。 -/
theorem linear_monic (a : L → S → A) (l : L) (s : S) : (linear a l s).Monic :=
  monic_X_sub_C _

/-- 構成16.8 の多項式と補題D.1 の有限族の多項式の一致。 -/
theorem product_linear (a : L → S → A) (l : L) (V : Set S) :
    product (linear a) l V = split (fun s : V => a l s) := rfl

/-- 構成16.8 の正則読み出しから作る診断複体。 -/
abbrev scalarComplex (t : B ⟶ Spec (.of A)) (a : L → S → A) (Λ : Type u) [Ring Λ]
    [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :=
  complex t (product (linear a)) (product_dvd (linear a)) Λ U h

end SHIGURE.Diagnostic.RootFamily
