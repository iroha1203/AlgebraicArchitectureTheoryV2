import Formal.SHIGURE.Part5.Diagnostics.ImageIndices

/-!
# 構成16.5　細辺・細面の分割と原始添字の対応

## Implementation notes

定理16.6 の行と列を本文の順に並べ、各ブロックから元の原始添字への写像を
部分型の射影にする。同じ像をもつ別々の出現も区別するため、像の集合で添字を置き換えない。
命題16.2 の対応 `m` のみで分割できる。退化面での `e02` の判定が本文の三辺の分類と
一致することには、別途 `vertical_iff` と `mixed_cases` で `m.Compatible` を使う。
以下の simp 補題は分割の適用を消して原始添字に戻す向きに限る。
-/

universe u
namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M)

/-- 構成16.5 の分類に使う補助同値。命題16.2 の部分写像の値だけで退化を判定する。 -/
private def splitOption {X Y : Type*} (g : X → Option Y) :
    {x // g x = none} ⊕ {x // (g x).isSome} ≃ X :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ =>
    Option.ne_none_iff_isSome.symm)).trans (Equiv.sumCompl fun x => g x = none)

/-- 構成16.5 の辺の分割。命題16.2 の辺の対応から定理16.6 の行を得る。 -/
def edgePartition : VerticalEdge m ⊕ HorizontalEdge m ≃ K.E :=
  splitOption m.e

/-- 構成16.5 の退化辺に `edgePartition` を適用し、定理16.6 の A の列添字を得る。 -/
@[simp] theorem edgePartition_apply_vertical (a : VerticalEdge m) :
    edgePartition m (.inl a) = a.val := rfl

/-- 構成16.5 の写る辺に `edgePartition` を適用し、定理16.6 の B₀ の列添字を得る。 -/
@[simp] theorem edgePartition_apply_horizontal (a : HorizontalEdge m) :
    edgePartition m (.inr a) = a.val := rfl

/-- 構成16.5 の面の分割。命題16.2 の面と辺の対応から定理16.6 の列を得る。 -/
def facePartition : VerticalFace m ⊕ MixedFace m ⊕ HorizontalFace m ≃ K.F :=
  let p := fun f => m.f f = none
  let e := fun f => m.e (K.e02 f)
  let degenerate : VerticalFace m ⊕ MixedFace m ≃ Subtype p :=
    (Equiv.sumCongr
      (Equiv.subtypeSubtypeEquivSubtypeInter p fun f => e f = none).symm
      (Equiv.subtypeSubtypeEquivSubtypeInter p fun f => (e f).isSome).symm).trans
        (splitOption fun f : Subtype p => e f.val)
  (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr degenerate (Equiv.refl _)).trans (splitOption m.f))

/-- 構成16.5 の垂直面に `facePartition` を適用し、定理16.6 の V の列添字を得る。 -/
@[simp] theorem facePartition_apply_vertical (f : VerticalFace m) :
    facePartition m (.inl f) = f.val := rfl

/-- 構成16.5 の混在面に `facePartition` を適用し、定理16.6 の D と B の共通の列添字を得る。 -/
@[simp] theorem facePartition_apply_mixed (f : MixedFace m) :
    facePartition m (.inr (.inl f)) = f.val := rfl

/-- 構成16.5 の写る面に `facePartition` を適用し、定理16.6 の H の列添字を得る。 -/
@[simp] theorem facePartition_apply_horizontal (f : HorizontalFace m) :
    facePartition m (.inr (.inr f)) = f.val := rfl

end SHIGURE.Diagnostic.Image
