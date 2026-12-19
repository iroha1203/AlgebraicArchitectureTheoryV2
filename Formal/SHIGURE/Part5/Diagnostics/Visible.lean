import Formal.SHIGURE.Part5.Diagnostics.Cells
import Mathlib.Tactic.Simps.Basic

/-!
# 定義16.1　下位セルの支持と可視部分セル系

## Implementation notes

定義16.1 のラベルに対する値の逆像を `A : Set T` として受け取る。これで命題16.2 の
支持制限も同じ構成で扱える。可視なセルは存在命題を条件とする部分型とする。
witnessとの依存対を使うと、同じラベルに複数のwitnessがあるセルが重複する。
各次元の部分型を取り出す操作を分けておくと、存在命題の同値から
制限前後のセル系の一致が従う。可視性を判定してから共通部分を取る方法では、
別々のwitnessが二つの条件を満たす場合も残る。
-/

universe u v

namespace SHIGURE.Diagnostic.Support

variable {K : Cells.{u}} {T : Type v} {U : Support K T}

/-- 定義16.1 の一般支持の API。面から辺 01 を経て第零頂点への包含を得る。 -/
theorem FaceMono.v0 (h : U.FaceMono) (x : K.F) : U.f x ⊆ U.v (K.s (K.e01 x)) :=
  (h.first x).trans (h.src _)

/-- 定義16.1 の一般支持の API。面から辺 01 を経て第一頂点への包含を得る。 -/
theorem FaceMono.v1 (h : U.FaceMono) (x : K.F) : U.f x ⊆ U.v (K.t (K.e01 x)) :=
  (h.first x).trans (h.tgt _)

/-- 定義16.1 の一般支持の API。面から辺 02 を経て第二頂点への包含を得る。 -/
theorem FaceMono.v2 (h : U.FaceMono) (x : K.F) : U.f x ⊆ U.v (K.t (K.e02 x)) :=
  (h.middle x).trans (h.tgt _)

/-- 定義16.1 の支持の外延性。各次元で全セルの支持を比較する。 -/
@[ext]
theorem ext {W : Support K T} (hv : ∀ x, U.v x = W.v x) (he : ∀ x, U.e x = W.e x)
    (hf : ∀ x, U.f x = W.f x) : U = W := by
  cases U
  cases W
  congr 1
  · exact funext hv
  · exact funext he
  · exact funext hf

variable (a : K.V → Set T)

/-- 定義16.1 の交差生成の API。頂点には指定された支持を使う。 -/
theorem generated_v (x : K.V) : (generated K a).v x = a x := rfl

/-- 定義16.1 の交差生成の API。辺の支持を両端で計算する。 -/
theorem generated_e (x : K.E) : (generated K a).e x = a (K.s x) ∩ a (K.t x) := rfl

/-- 定義16.1 の交差生成の API。面の支持を三辺で計算する。 -/
theorem generated_f (x : K.F) : (generated K a).f x =
    (generated K a).e (K.e01 x) ∩ (generated K a).e (K.e02 x) ∩
      (generated K a).e (K.e12 x) := rfl

/-- 定義16.1 の交差生成の API。三頂点の一致から面の支持を頂点支持だけで計算する。 -/
theorem generated_f_vertices (x : K.F) : (generated K a).f x =
    a (K.s (K.e01 x)) ∩ a (K.t (K.e01 x)) ∩ a (K.t (K.e02 x)) := by
  rw [generated_f, generated_e, generated_e, generated_e, ← K.v0, ← K.v1, ← K.v2]
  exact Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.2.2⟩,
    fun h => ⟨⟨h.1, h.1.1, h.2⟩, h.1.2, h.2⟩⟩

/-- 命題16.2 で用いる定義16.1 の支持の制限。各射影を元の支持と指定集合の交差に簡約する。 -/
@[simps]
def restrict (U : Support K T) (B : Set T) : Support K T where
  v x := U.v x ∩ B
  e x := U.e x ∩ B
  f x := U.f x ∩ B

/-- 定義16.1 の一般支持の API。各下位セルへの包含は同じ集合との交差で保たれる。 -/
theorem FaceMono.restrict (h : U.FaceMono) (B : Set T) : (U.restrict B).FaceMono where
  src x := Set.inter_subset_inter_left B (h.src x)
  tgt x := Set.inter_subset_inter_left B (h.tgt x)
  first x := Set.inter_subset_inter_left B (h.first x)
  middle x := Set.inter_subset_inter_left B (h.middle x)
  last x := Set.inter_subset_inter_left B (h.last x)

/-- 命題16.2 の支持制限の API。二つの制限を交差への制限として計算する。 -/
theorem restrict_restrict (U : Support K T) (A B : Set T) :
    (U.restrict A).restrict B = U.restrict (A ∩ B) :=
  ext (fun _ => Set.inter_assoc _ _ _) (fun _ => Set.inter_assoc _ _ _)
    (fun _ => Set.inter_assoc _ _ _)

/-- 定義16.1 の交差生成の API。命題16.2 の支持制限を頂点に先に施しても一致する。 -/
theorem restrict_generated (B : Set T) :
    (generated K a).restrict B = generated K (fun x => a x ∩ B) := by
  apply ext
  · exact fun _ => rfl
  · exact fun _ => Set.inter_inter_distrib_right _ _ _
  · intro x
    rw [restrict_f, generated_f_vertices, generated_f_vertices,
      ← Set.inter_inter_distrib_right, ← Set.inter_inter_distrib_right]

/-- 定義16.1 の部分セル系を作る補助構成。端点と三辺に関する閉性を使い、
三頂点の等式と各次元の有限性を元のセル系から引き継ぐ。 -/
private def subcells (K : Cells.{u}) (P : K.V → Prop) (Q : K.E → Prop) (R : K.F → Prop)
    (s : ∀ x, Q x → P (K.s x)) (t : ∀ x, Q x → P (K.t x))
    (e01 : ∀ x, R x → Q (K.e01 x)) (e02 : ∀ x, R x → Q (K.e02 x))
    (e12 : ∀ x, R x → Q (K.e12 x)) : Cells.{u} where
  V := Subtype P
  E := Subtype Q
  F := Subtype R
  s x := ⟨K.s x.val, s _ x.property⟩
  t x := ⟨K.t x.val, t _ x.property⟩
  e01 x := ⟨K.e01 x.val, e01 _ x.property⟩
  e02 x := ⟨K.e02 x.val, e02 _ x.property⟩
  e12 x := ⟨K.e12 x.val, e12 _ x.property⟩
  v0 x := Subtype.ext (K.v0 x.val)
  v1 x := Subtype.ext (K.v1 x.val)
  v2 x := Subtype.ext (K.v2 x.val)

/-- 定義16.1 の支持包含による可視性の継承。同じwitnessを下位セルで使う。 -/
private theorem pass_witness {A B C : Set T} (h : B ⊆ C) :
    (∃ t, t ∈ B ∧ t ∈ A) → ∃ t, t ∈ C ∧ t ∈ A
  | ⟨t, ht, ha⟩ => ⟨t, h ht, ha⟩

/-- 定義16.1 の可視部分セル系。一般支持の包含から下位セルについて閉じる。
各次元を部分型に、射影を元のセル系の端点・三辺に向けて簡約する。 -/
@[simps! V E F s_coe t_coe e01_coe e02_coe e12_coe]
def visible (U : Support K T) (h : U.FaceMono) (A : Set T) : Cells.{u} :=
  subcells K (fun x => ∃ t, t ∈ U.v x ∧ t ∈ A) (fun x => ∃ t, t ∈ U.e x ∧ t ∈ A)
    (fun x => ∃ t, t ∈ U.f x ∧ t ∈ A)
    (fun x => pass_witness (h.src x)) (fun x => pass_witness (h.tgt x))
    (fun x => pass_witness (h.first x)) (fun x => pass_witness (h.middle x))
    (fun x => pass_witness (h.last x))

/-- 定義16.1 の可視部分セル系の API。各次元の支持族 `C` について、
可視性のwitnessがいくつあってもセル `x` の座標は一つだけである。 -/
theorem existsUnique_visible_iff {X : Type u} (C : X → Set T) (A : Set T) (x : X) :
    (∃! y : {z // ∃ t, t ∈ C z ∧ t ∈ A}, y.val = x) ↔ ∃ t, t ∈ C x ∧ t ∈ A := by
  constructor
  · rintro ⟨y, rfl, _⟩
    exact y.property
  · exact fun hx => ⟨⟨x, hx⟩, rfl, fun _ he => Subtype.ext he⟩

/-- 定義16.1 の可視部分セル系の API。命題16.2 の支持制限を加えると、
同じwitnessがラベルの逆像と制限集合の両方に属するセルを得る。 -/
theorem visible_restrict (U : Support K T) (h : U.FaceMono) (B A : Set T) :
    (U.restrict B).visible (h.restrict B) A = U.visible h (A ∩ B) := by
  rw [Set.inter_comm A B]
  unfold visible
  congr 1 <;> funext x <;> simp only [restrict_v, restrict_e, restrict_f, Set.mem_inter_iff,
    and_assoc]

end SHIGURE.Diagnostic.Support
