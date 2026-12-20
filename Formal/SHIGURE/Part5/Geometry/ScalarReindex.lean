import Formal.SHIGURE.Part5.Geometry.ScalarInput
import Formal.SHIGURE.Part5.Geometry.RootProduct

/-!
# 定理16.9　根の座標と可視セルの対応

## Implementation notes

補題D.1 の根の座標を定義16.1 のラベルごとに並べ替える。支持に属する Source を
座標に含めると値の合流時に重複するため、実現性は存在命題で表す。値だけを
`ULift` で移して、可視セル上の関数の族を小 étale site の茎と同じ宇宙で扱う。
セルの型を任意に取ると、頂点、辺、面に共通の同値が使える。
-/

open SHIGURE.FiniteRoot
noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Scalar

variable {S L A Ω : Type u} [CommRing A] [Field Ω] (a : L → S → A) (b : A →+* Ω)
    {I : Type v} (C : I → Set S)

/-- 定理16.9 の幾何点で構成16.8 の正則読み出しを評価する。 -/
abbrev evalAt (l : L) (s : S) : ULift.{u+1} Ω := ULift.up (b (a l s))

/-- 定理16.9 の `evalAt` の計算規則。定義16.1 の評価を幾何点の値に戻す。 -/
theorem evalAt_down (l : L) (s : S) :
    ((data (evalAt a b)).value l s).down = b (a l s) := rfl

/-- 定理16.9 の定義16.1 側の座標。支持族は構成16.8 の各次数から取る。 -/
abbrev LabelIndex :=
  Σ w : Label (data (evalAt a b)).value,
    {i : I // ∃ s ∈ C i, s ∈ labelSet (data (evalAt a b)).value id Function.surjective_id w}

variable [Finite S]

/-- 構成16.8 の有限支持から得た各多項式に補題D.1 を適用したときの茎の座標。 -/
abbrev RootIndex :=
  Σ j : I × L, ↥(values (RootFamily.product (RootFamily.linear a) j.2 (C j.1)) b)

/-- 定理16.9 の並べ替えに用いる補題D.1 の根の判定。構成16.8 の有限性で積を作る。 -/
theorem mem_root_iff (l : L) (V : Set S) (x : ULift.{u+1} Ω) :
    x.down ∈ values (RootFamily.product (RootFamily.linear a) l V) b ↔
      ∃ s ∈ V, (data (evalAt a b)).value l s = x := by
  classical
  letI := Fintype.ofFinite S
  rw [RootFamily.product_linear, values_split]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.val, s.property, congrArg ULift.up hs⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨⟨s, hs⟩, congrArg ULift.down hx⟩

/-- 定理16.9 の可視性の判定。構成16.8 の有限支持と恒等写像の十分性を使う。 -/
theorem mem_root_iff_visible (w : Label (data (evalAt a b)).value) (V : Set S) :
    w.2.val.down ∈ values (RootFamily.product (RootFamily.linear a) w.1 V) b ↔
      ∃ s ∈ V, s ∈ labelSet (data (evalAt a b)).value id Function.surjective_id w :=
  (mem_root_iff a b w.1 V w.2.val).trans
    (exists_mem_labelSet_iff _ id Function.surjective_id (fun _ _ _ h => congrArg _ h) w V).symm

/-- 定理16.9 の座標の同値。構成16.8 の有限支持上で読み出しを評価する。
射影は両方向ともセル、式、値へ簡約し、逆向きの書き換えは行わない。 -/
@[simps apply_snd_coe apply_fst_fst apply_fst_snd_coe
  symm_apply_fst_fst symm_apply_fst_snd symm_apply_snd_coe]
def reindex : RootIndex a b C ≃ LabelIndex a b C where
  toFun z :=
    ⟨⟨z.1.2, ⟨ULift.up z.2.val, by
      obtain ⟨s, _, hs⟩ := (mem_root_iff a b _ _ (ULift.up z.2.val)).mp z.2.property
      exact ⟨s, hs⟩⟩⟩, ⟨z.1.1, (mem_root_iff_visible a b _ _).mp z.2.property⟩⟩
  invFun y :=
    ⟨(y.2.val, y.1.1), ⟨y.1.2.val.down, (mem_root_iff_visible a b y.1 _).mpr y.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.Diagnostic.Scalar
