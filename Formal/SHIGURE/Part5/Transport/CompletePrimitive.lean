import Formal.SHIGURE.Part5.Transport.CompleteCoordinates
import Mathlib.Logic.Equiv.Set

/-!
# 系14.10a　原始対応から作る型付き記録

## Implementation notes

構成14.4 の名前・担体・値の型ごとの可逆な対応を、共通の添字族 e
として使う。型名ごとに完成した記録の同値を指定すると、同じ担体を
二箇所で異なる座標に送れてしまう。そこで元の型で添字づけた型の式から
目標の型と写像を同時に計算する。依存する型の族では、目標の添字を
逆対応で戻すため、基底の写像も帰納法の途中で必要になる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v i
noncomputable section
namespace SHIGURE.Transport.Solution.Complete

/-- 系14.10a の記録・パラメータ・証人を構成する型の式。
原始型の指定には構成14.4 の一つの対応族の添字を使う。 -/
inductive RecordType {I : Type i} {X Y : I → Type v} (e : ∀ a, X a ≃ Y a) :
    Type v → Type (max i (v+1)) where
  /-- 名前、担体、観測または量の値。 -/
  | atom (a : I) : RecordType e (X a)
  /-- 固定係数など、再添字づけで変わらない型。 -/
  | fixed (A : Type v) : RecordType e A
  /-- 証人や入力の対。 -/
  | pair {A B : Type v} (d : RecordType e A) (f : RecordType e B) : RecordType e (A × B)
  /-- 操作、状態写像または観測。 -/
  | arrow {A B : Type v} (d : RecordType e A) (f : RecordType e B) : RecordType e (A → B)
  /-- 関係や部分操作の定義域を一つ選ぶ型。 -/
  | region {A : Type v} (d : RecordType e A) : RecordType e (Set A)
  /-- 指定された定義域の元。 -/
  | domain {A : Type v} (d : RecordType e A) (P : Set A) : RecordType e ↥P
  /-- 各添字の型ごとに成分を選ぶ。 -/
  | pi {A : Type v} {B : A → Type v} (d : RecordType e A)
      (f : ∀ a, RecordType e (B a)) : RecordType e ((a : A) → B a)
  /-- 添字と、それに依存する証人を選ぶ。 -/
  | sigma {A : Type v} {B : A → Type v} (d : RecordType e A)
      (f : ∀ a, RecordType e (B a)) : RecordType e (Sigma B)
  /-- 比較を等式だけとした生の記録。 -/
  | discrete {A : Type v} (d : RecordType e A) : RecordType e (Discrete A)

namespace RecordType

variable {I : Type i} {X Y : I → Type v} {e : ∀ a, X a ≃ Y a}
  {A B C : Type v}

/-- 構成14.4 の再添字づけを型の構成について帰納的に延長する。
部分集合の元はその像の元に、写像は共役に送る。 -/
def reindex : {A : Type v} → RecordType e A → Σ T : Type v, A ≃ T
  | _, .atom a => ⟨_, e a⟩
  | _, .fixed A => ⟨_, Equiv.refl A⟩
  | _, .pair d f => ⟨_, Equiv.prodCongr (reindex d).2 (reindex f).2⟩
  | _, .arrow d f => ⟨_, Equiv.arrowCongr (reindex d).2 (reindex f).2⟩
  | _, .region d => ⟨_, Equiv.Set.congr (reindex d).2⟩
  | _, .domain d P => ⟨_, (reindex d).2.image P⟩
  | _, .pi d f => ⟨_, (Equiv.piCongrRight fun a => (reindex (f a)).2).trans
      (Equiv.piCongrLeft' (fun a => (reindex (f a)).1) (reindex d).2)⟩
  | _, .sigma d f => ⟨_, (Equiv.sigmaCongrRight fun a => (reindex (f a)).2).trans
      (Equiv.sigmaCongrLeft' (β := fun a => (reindex (f a)).1) (reindex d).2)⟩
  | _, .discrete d => ⟨_, discreteEquiv.trans ((reindex d).2.trans discreteEquiv.symm)⟩

/-- 系14.10a の目標の成分型。 -/
def target (d : RecordType e A) : Type v := d.reindex.1

/-- 系14.10a の成分写像と逆対応。 -/
def change (d : RecordType e A) : A ≃ d.target := d.reindex.2

/-- 指定した定義域上でのみ評価する操作の型。 -/
def partialMap (d : RecordType e A) (f : RecordType e B) (P : Set A) :
    RecordType e (↥P → B) := (d.domain P).arrow f

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S}

/-- 各データ型と各規則のパラメータを同一の原始対応から構成し、
設定14.9(1) の規則の輸送に渡す。適用域は系14.10a の原始式で指定する。 -/
def coordinates (d : ∀ j, RecordType e (R.Data j)) (p : ∀ r, RecordType e (R.Parameter r))
    (test : ∀ r, Test (R.Parameter r × ((j : Fin (S.arity r)) → R.Data (S.inputType r j))))
    (describes : ∀ r, (test r).holds = R.domain r) : Coordinates R where
  data j := (d j).target
  param r := (p r).target
  t j := (d j).change
  p r := (p r).change
  test := test
  describes := describes

end RecordType
end SHIGURE.Transport.Solution.Complete
