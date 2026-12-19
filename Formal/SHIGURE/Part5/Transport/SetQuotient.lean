import Formal.SHIGURE.Part5.Transport.SetCongruence

/-!
# 構成14.6b　集合値の多 sort 等式理論における合同関係による商

## Implementation notes

第1章の構造と同じく、各操作の入力は各 sort の商集合への代入とする。
入力列全体の商を使うと、この代入との同一視が別に必要になる。
各変数に与えられた同値類から代表元を取り、合同性によって任意の代表元で
同じ出力の類を得ることを示す。これにより空の sort にも既定の元を要求しない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

/-- 構成14.6b の全域操作と量に共通の降下。合同性から射影と可換な商操作を得る。 -/
private theorem exists_quotientOperation {S : Type u} {X : S → Type u}
    (J : ∀ s, Setoid (X s)) {Γ : List S} {t : S} (f : Assignment X Γ → X t)
    (h : ∀ x y : Assignment X Γ, (∀ {s} (v : Var Γ s), (J s).r (x v) (y v)) →
      (J t).r (f x) (f y)) :
    ∃ g : Assignment (fun s => Quotient (J s)) Γ → Quotient (J t),
      ∀ x : Assignment X Γ, Quotient.mk (J t) (f x) = g (x.map fun s => Quotient.mk (J s)) := by
  refine ⟨fun y => Quotient.mk (J t) (f (y.map fun s => Quotient.out (s := J s))), ?_⟩
  intro x
  symm
  apply Quotient.sound
  apply h
  intro s v
  exact Quotient.mk_out (s := J s) (x v)

variable {σ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial]
    {A : Structure σ} {J : ∀ s, Setoid (A.carrier s)} (c : Compatible A J)

/-- 構成14.6b の集合値の場合の商構造。等式理論の署名には関係と部分操作がない。 -/
def quotient : Structure σ where
  carrier s := Quotient (J s)
  total f := (exists_quotientOperation J (A.total f) (c.total f)).choose
  quantity q := (exists_quotientOperation J (A.quantity q) (c.quantity q)).choose
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

/-- 構成14.6b の商への標準射。各操作の降下時に示した可換性を使う。 -/
def project : A ⟶ quotient c where
  onSort s := Quotient.mk (J s)
  total_comm f := (exists_quotientOperation J (A.total f) (c.total f)).choose_spec
  quantity_comm q := (exists_quotientOperation J (A.quantity q) (c.quantity q)).choose_spec
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- 標準射の各成分を合同関係の同値類で計算する。 -/
theorem project_apply (s : σ.SortType) (x : A.carrier s) :
    (project c).onSort s x = Quotient.mk (J s) x := rfl

/-- 構成14.6b で商からの射の一意性に使う、各 sort での標準射の全射性。 -/
theorem project_surjective (s : σ.SortType) : Function.Surjective ((project c).onSort s) :=
  fun y => ⟨Quotient.out y, Quotient.out_eq y⟩

/-- 構成14.6b で目標 Law を検証するため、商への代入を元の構造に持ち上げる。 -/
theorem assignment_surjective (Γ : List σ.SortType) :
    Function.Surjective (Assignment.map (Γ := Γ) (project c).onSort) := by
  intro y
  refine ⟨y.map (fun s => Quotient.out (s := J s)), ?_⟩
  exact Assignment.ext fun v => Quotient.out_eq (y v)

end SHIGURE.Transport.Equational
