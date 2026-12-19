import Formal.SHIGURE.Part5.Transport.CompletePrimitive

/-!
# 系14.10a　記録を構成する各型での計算

## Implementation notes

依存和の成分の式は目標の添字で述べる。逆対応で始域をそろえると
異なる添字の証人の等式を仮定せずにすむ。許容式に現れる写像についても
同じ型の式の計算を使い、原始式の移動と記録の輸送を比較する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v i
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.RecordType
variable {I : Type i} {X Y : I → Type v} {e : ∀ a, X a ≃ Y a}
  {A B C : Type v} (d : RecordType e A) (f : RecordType e B) (g : RecordType e C)

/-- 原始成分では構成14.4 で与えられた写像をそのまま使う。 -/
theorem change_atom (a : I) : (atom a : RecordType e (X a)).change = e a := rfl

/-- 固定係数を含む固定成分の座標は恒等対応。 -/
theorem change_fixed : (fixed A : RecordType e A).change = Equiv.refl A := rfl

/-- 生記録を離散圏に入れる前後で同じ座標を使う。 -/
theorem change_discrete (x : A) :
    d.discrete.change (Discrete.mk x) = Discrete.mk (d.change x) := rfl

/-- 系14.10a の証人の対は各成分ごとに移る。 -/
theorem change_pair (x : A) (y : B) :
    (d.pair f).change (x,y) = (d.change x,f.change y) := rfl

/-- 操作・状態写像と観測を送る構成14.4 の共役。 -/
theorem change_arrow (h : A → B) :
    (d.arrow f).change h = f.change ∘ h ∘ d.change.symm := rfl

/-- 系14.10a の原始読み取りの式。入力を送る写像は観測の共役で相殺される。 -/
theorem change_apply (h : A → B) (x : A) :
    ((d.arrow f).change h : d.target → f.target) (d.change x) = f.change (h x) :=
  congrArg (fun a => f.change (h a)) (d.change.symm_apply_apply x)

/-- 系14.10a の状態射の合成。中間の担体に同じ対応を使うので逆写像が消える。 -/
theorem change_comp (h : A → B) (k : B → C) :
    (d.arrow g).change (k ∘ h) =
      ((f.arrow g).change k : f.target → g.target) ∘
        ((d.arrow f).change h : d.target → f.target) :=
  Equiv.arrowCongr_comp d.change f.change g.change h k

/-- 関係と定義域は共通の入力型の写像による像となる。 -/
theorem change_region (P : Set A) : d.region.change P = d.change '' P := rfl

/-- 関係と定義域への所属は保存かつ反映される。 -/
theorem mem_region_iff (P : Set A) (x : A) :
    d.change x ∈ (show Set d.target from d.region.change P) ↔ x ∈ P := by
  change d.change x ∈ d.change '' P ↔ x ∈ P
  simp

/-- 定義域上の元も全入力上の写像で運ぶ。 -/
theorem change_domain (P : Set A) (x : P) :
    (d.domain P).change x = d.change.image P x := rfl

/-- 部分操作では、共役の計算がその定義域の上で成り立つ。 -/
theorem change_partial (P : Set A) (h : ↥P → B) (x : P) :
    ((d.partialMap f P).change h : ↥(d.change '' P) → f.target)
      (d.change.image P x) = f.change (h x) :=
  (d.domain P).change_apply f h x

variable {D : A → Type v} (w : ∀ a, RecordType e (D a))

/-- 依存積では目標の各名前を逆対応で引き戻して成分を読む。 -/
theorem change_pi (x : ∀ a, D a) (y : d.target) :
    ((d.pi w).change x : ∀ b : d.target, (w (d.change.symm b)).target) y =
      (w (d.change.symm y)).change (x (d.change.symm y)) := rfl

/-- 依存和では名前と対応する証人を同時に運ぶ。 -/
theorem change_sigma (y : d.target) (x : D (d.change.symm y)) :
    (d.sigma w).change ⟨d.change.symm y,x⟩ =
      (⟨y,(w (d.change.symm y)).change x⟩ :
        Σ b : d.target, (w (d.change.symm b)).target) := by
  apply (d.sigma w).change.apply_eq_iff_eq_symm_apply.mpr
  exact congrArg (fun z : D (d.change.symm y) => Sigma.mk (β := D) (d.change.symm y) z)
    ((w (d.change.symm y)).change.symm_apply_apply x).symm

/-- 固定図式を含む等式の移動は、両辺を同じ記録の写像として共役する。 -/
theorem move_equal (h k : A → B) :
    (Test.equal f.change h k).move d.change =
      Test.equal f.change.symm ((d.arrow f).change h) ((d.arrow f).change k) := rfl

/-- 関係の移動は、入力の共役と関係の像を記録と同じ対応で計算する。 -/
theorem move_member (h : A → B) (P : Set B) :
    (Test.member f.change h P).move d.change =
      Test.member f.change.symm ((d.arrow f).change h) (f.region.change P) := rfl

end SHIGURE.Transport.Solution.Complete.RecordType
