import Formal.SHIGURE.Part5.Transport.SetFree
import Mathlib.Data.Setoid.Basic

/-!
# 構成14.6b　多 sort 合同関係の生成

## Implementation notes

各 sort の同値関係には mathlib の Setoid を使う。同時に全ての演算で
合同である候補だけをとり、各 sort で交差する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {σ : Signature.{u}} (A : Structure σ)

/-- 同じ sort の元を関係づける二項関係の族。 -/
abbrev Pairs := ∀ s, A.carrier s → A.carrier s → Prop

/-- 多 sort の同値関係族が各操作について合同であること。 -/
structure Compatible (J : ∀ s, Setoid (A.carrier s)) : Prop where
  /-- 全域操作に対する合同性。 -/
  total (f : σ.Total) (x y : Assignment A.carrier (σ.totalArity f).inputs) :
    (∀ {s} (v : Var (σ.totalArity f).inputs s), (J s).r (x v) (y v)) →
      (J (σ.totalArity f).output).r (A.total f x) (A.total f y)
  /-- 量に対する合同性。 -/
  quantity (q : σ.Quantity) (x y : Assignment A.carrier (σ.quantityArity q).inputs) :
    (∀ {s} (v : Var (σ.quantityArity q).inputs s), (J s).r (x v) (y v)) →
      (J (σ.quantityArity q).output).r (A.quantity q x) (A.quantity q y)

variable (D : Pairs A)

/-- 指定した生成対を含む全合同関係の交差。 -/
def generated (s) : Setoid (A.carrier s) where
  r x y := ∀ J : ∀ t, Setoid (A.carrier t), Compatible A J →
    (∀ t a b, D t a b → (J t).r a b) → (J s).r x y
  iseqv := {
    refl := fun x J _ _ => (J s).refl x
    symm := fun e J c d => (J s).symm (e J c d)
    trans := fun e e' J c d => (J s).trans (e J c d) (e' J c d) }

/-- 交差は生成対を含む。 -/
theorem contains (s x y) (e : D s x y) : (generated A D s).r x y :=
  fun _ _ d => d s x y e

/-- 交差は全ての演算で合同になる。 -/
theorem compatible : Compatible A (generated A D) where
  total f x y e J c d := c.total f x y (fun v => e v J c d)
  quantity q x y e J c d := c.quantity q x y (fun v => e v J c d)

/-- 指定した生成対を含む合同関係は生成された合同関係を含む。 -/
theorem least {J : ∀ s, Setoid (A.carrier s)} (c : Compatible A J)
    (d : ∀ s x y, D s x y → (J s).r x y) (s) : generated A D s ≤ J s :=
  fun _ _ e => e J c d

end SHIGURE.Transport.Equational
