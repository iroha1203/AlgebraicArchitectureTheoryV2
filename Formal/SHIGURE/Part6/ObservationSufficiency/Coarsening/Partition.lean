import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# 構成20.8　有限表上の分割の列挙

## Implementation notes

商と包含順序には `Setoid` を使う。商の等号を計算するために関係の判定を添える。
全候補を生成する段階では二値表を列挙し、三公理の有限検査で絞る。
関係の代表元を一つずつ指定すると、同じ分割の重複と代表の選択が生じる。
-/

namespace SHIGURE.Coarsening

universe u v

/-- 構成20.8 の一つの分割。有限表では各対の所属を検査できる。 -/
structure Partition (X : Type u) where
  /-- 構成20.8 で包含を比較する同値関係。 -/
  rel : Setoid X
  /-- 候補の二値表から得られる関係の判定。 -/
  test : DecidableRel rel.r

namespace Partition

variable {X : Type u} {Y : Type v}

attribute [instance] test

/-- `Partition` の外延性。各対の所属が等しければ判定の実装によらず一致する。 -/
@[ext] theorem ext {P Q : Partition X} (h : ∀ x y, P.rel x y ↔ Q.rel x y) : P = Q := by
  have e := Setoid.ext h
  cases P
  cases Q
  cases e
  congr
  exact Subsingleton.elim _ _

/-- 構成20.8 の分割と mathlib の同値関係の対応。判定を添えても候補を失わない。 -/
theorem exists_rel (s : Setoid X) : ∃ P : Partition X, P.rel = s := by
  classical
  exact ⟨⟨s, fun x y => inferInstanceAs (Decidable (s x y))⟩, rfl⟩

/-- 構成20.8 の関係の包含順序を `Setoid` から引き戻す。 -/
instance : PartialOrder (Partition X) :=
  PartialOrder.lift rel fun _ _ h => ext fun x y => by rw [h]

/-- `Partition` の包含の点ごとの判定式。 -/
theorem le_iff {P Q : Partition X} : P ≤ Q ↔ ∀ x y, P.rel x y → Q.rel x y :=
  ⟨fun h _ _ e => h e, fun h _ _ e => h _ _ e⟩

/-- 構成20.8 の有限検査で使用する包含判定。 -/
instance [Fintype X] : DecidableLE (Partition X) :=
  fun _ _ => decidable_of_iff _ le_iff.symm

/-- 構成20.8 の分割の等号を互いの包含で判定する。 -/
instance [Fintype X] : DecidableEq (Partition X) :=
  fun _ _ => decidable_of_iff _ le_antisymm_iff.symm

/-- 全併合はすべての分割を含む。 -/
instance : OrderTop (Partition X) where
  top := ⟨⊤, fun _ _ => isTrue trivial⟩
  le_top _ := le_top (α := Setoid X)

/-- 恒等分割はすべての分割に含まれる。 -/
instance [DecidableEq X] : OrderBot (Partition X) where
  bot := ⟨⊥, fun x y => inferInstanceAs (Decidable (x = y))⟩
  bot_le _ := bot_le (α := Setoid X)

/-- 構成20.8 の商集合。剰余類の比較には分割の判定を使う。 -/
abbrev Class (P : Partition X) := Quotient P.rel

/-- 商の等号判定は原始表の二元の同値判定に帰着する。 -/
instance (P : Partition X) : DecidableEq P.Class :=
  @Quotient.decidableEq _ P.rel P.test

/-- 構成20.8 の商の全列挙を元の表から得る。 -/
instance (P : Partition X) [Fintype X] : Fintype P.Class :=
  @Quotient.fintype _ _ P.rel P.test

/-- 構成20.8 の商写像。頂点と reading の値の両方に用いる。 -/
def proj (P : Partition X) : X → P.Class := Quotient.mk P.rel

/-- `proj` の同じ像を持つ条件。 -/
theorem proj_eq {P : Partition X} {x y : X} : P.proj x = P.proj y ↔ P.rel x y :=
  Quotient.eq

/-- `proj` は全射であり、商支持の合併に使う代表が存在する。 -/
theorem surjective (P : Partition X) : Function.Surjective P.proj :=
  Quotient.mk_surjective

/-- 恒等分割の商写像の単射性。 -/
theorem bot_injective [DecidableEq X] :
    Function.Injective (⊥ : Partition X).proj := fun _ _ h => proj_eq.mp h

/-- 全併合の商では任意の対の像が一致する。 -/
theorem top_proj (x y : X) : (⊤ : Partition X).proj x = (⊤ : Partition X).proj y :=
  proj_eq.mpr trivial

/-- 構成20.8 の具体例で値の等しさを用いて分割を指定する。 -/
def kernel [DecidableEq Y] (f : X → Y) : Partition X :=
  ⟨Setoid.ker f, fun x y => inferInstanceAs (Decidable (f x = f y))⟩

/-- `kernel` の商写像の一致はラベル一致と同値。 -/
theorem kernel_proj [DecidableEq Y] {f : X → Y} {x y : X} :
    (kernel f).proj x = (kernel f).proj y ↔ f x = f y :=
  proj_eq

/-- 列挙用の二値表を同値関係の公理で検査する。 -/
private def check [Fintype X] (b : X → X → Bool) :
    Decidable (Equivalence (fun x y => b x y = true)) :=
  decidable_of_iff
    ((∀ x, b x x = true) ∧ (∀ x y, b x y = true → b y x = true) ∧
      (∀ x y z, b x y = true → b y z = true → b x z = true))
    ⟨fun h => ⟨h.1, fun {_ _} => h.2.1 _ _, fun {_ _ _} => h.2.2 _ _ _⟩,
      fun h => ⟨h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans⟩⟩

/-- 構成20.8 の分割の全列挙。二値表への往復は各対の所属を保つ。 -/
instance [Fintype X] [DecidableEq X] : Fintype (Partition X) := by
  letI : DecidablePred (fun b : X → X → Bool => Equivalence (fun x y => b x y = true)) :=
    check
  exact Fintype.ofEquiv
    {b : X → X → Bool // Equivalence (fun x y => b x y = true)}
    { toFun := fun b => ⟨⟨fun x y => b.val x y = true, b.property⟩, fun x y =>
        inferInstanceAs (Decidable (b.val x y = true))⟩
      invFun := fun P => ⟨fun x y => decide (P.rel x y), by
        simp only [decide_eq_true_eq]
        exact P.rel.iseqv⟩
      left_inv := by
        intro b
        apply Subtype.ext
        funext x y
        change decide (b.val x y = true) = b.val x y
        simp
      right_inv := by
        intro P
        apply ext
        intro x y
        exact decide_eq_true_iff }

end Partition
end SHIGURE.Coarsening
