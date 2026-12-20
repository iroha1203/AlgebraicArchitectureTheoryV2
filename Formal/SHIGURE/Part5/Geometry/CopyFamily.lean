import Formal.SHIGURE.Part5.Geometry.ScalarInput
import Mathlib.Data.Finite.Sigma

/-!
# 定理D.3　有限個のセル系の別名による複製

## Implementation notes

異なるコピー間で読み出しが等しい場合にも、各セルの支持は同じコピーの Source だけを
含むようにする。コピー番号を読み出しの値に加えると原始式を変更してしまうので、
セルと Source の型の直和にだけ番号を持たせる。
-/

noncomputable section
universe v w
namespace SHIGURE.Diagnostic.Copies

variable {I : Type} [Finite I] {S : I → Type} [∀ i, Finite (S i)]
  {K : I → Cells.{0}} (U : ∀ i, Support (K i) (S i)) (h : ∀ i, (U i).FaceMono)

/-- 定理D.3 の有限個のセル系の直和。面の符号と辺の向きをコピーごとに保存する。 -/
def cells (K : I → Cells.{0}) : Cells.{0} where
  V := Σ i, (K i).V
  E := Σ i, (K i).E
  F := Σ i, (K i).F
  s e := ⟨e.1, (K e.1).s e.2⟩
  t e := ⟨e.1, (K e.1).t e.2⟩
  e01 f := ⟨f.1, (K f.1).e01 f.2⟩
  e02 f := ⟨f.1, (K f.1).e02 f.2⟩
  e12 f := ⟨f.1, (K f.1).e12 f.2⟩
  v0 f := congrArg (Sigma.mk f.1) ((K f.1).v0 f.2)
  v1 f := congrArg (Sigma.mk f.1) ((K f.1).v1 f.2)
  v2 f := congrArg (Sigma.mk f.1) ((K f.1).v2 f.2)

/-- 定理D.3 の複製した支持。各セルはそのコピーに属する Source だけを読む。 -/
def support : Support (cells K) (Σ i, S i) where
  v x := Sigma.mk x.1 '' (U x.1).v x.2
  e x := Sigma.mk x.1 '' (U x.1).e x.2
  f x := Sigma.mk x.1 '' (U x.1).f x.2

omit [∀ i, Finite (S i)] in
include h in
/-- 定理D.3 の各コピーの支持の単調性から、合併後の構成16.8 の条件を得る。 -/
theorem mono : (support U).FaceMono where
  src e := Set.image_mono ((h e.1).src e.2)
  tgt e := Set.image_mono ((h e.1).tgt e.2)
  first f := Set.image_mono ((h f.1).first f.2)
  middle f := Set.image_mono ((h f.1).middle f.2)
  last f := Set.image_mono ((h f.1).last f.2)

variable {W : Type v} (a : ∀ i, S i → W)

/-- 定理D.3 の一つの式。コピー内で元の読み出しを使う。 -/
def readings (_ : Unit) (s : Σ i, S i) : W := a s.1 s.2

/-- 定理D.3 の各コピーに共通の式添字を取る診断入力。 -/
abbrev diagram := Scalar.input (readings a) (support U) (mono U h)

/-- 定理D.3 のコピー単独での診断入力。 -/
abbrev part (i : I) := Scalar.input (fun _ : Unit => a i) (U i) (h i)

omit [Finite I] [∀ i, Finite (S i)] in
/-- 定理D.3 のコピー i 内での値の可視性は直和の前後で一致する。 -/
theorem seen_iff (i : I) (V : Set (S i)) (w : W) :
    (∃ s ∈ Sigma.mk i '' V, readings a () s = w) ↔ ∃ t ∈ V, a i t = w := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
    exact ⟨t, ht, e⟩
  · rintro ⟨t, ht, e⟩
    exact ⟨_, ⟨t, ht, rfl⟩, e⟩

end SHIGURE.Diagnostic.Copies
