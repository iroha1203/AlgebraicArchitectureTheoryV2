import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport

/-!
# 定理16.24　二領域を選ぶセルと実際の交差

## Implementation notes

定義16.1 の可視性を使い、交差だけは二つの点の組を読む。二つの点に同じラベル条件を課し、同じ点であることは求めない。各ラベルの関数を Family でまとめるので、元の診断複体と同じ座標で制限を取れる。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

/-- 定理16.24 の比較対象。定義16.1 の支持とラベルごとに点を選ぶ条件。 -/
structure Area (K : Cells.{u}) (T : Type v) (I : Type i) where
  /-- 各セルの支持。 -/
  support : Support K T
  /-- 下位セルへの支持包含。 -/
  mono : support.FaceMono
  /-- 各ラベルの値集合。 -/
  values : I → Set T

namespace Area
variable (P : Area K T I)

/-- 定理16.24 のラベル別セル系。 -/
def cells (l : I) := P.support.visible P.mono (P.values l)

/-- 定理16.24 のラベル別複体をまとめた定義16.1 の複体。 -/
abbrev complex (Λ : Type r) [CommRing Λ] := Family.complex P.cells Λ

/-- 定理16.24 の一つの領域。各セルの支持を指定集合に制限する。 -/
def part (A : Set T) : Area K T I :=
  ⟨P.support.restrict A,P.mono.restrict A,P.values⟩

/-- 定理16.24 の一つの領域における可視系。 -/
theorem cells_part (A : Set T) (l : I) :
    (P.part A).cells l = P.support.visible P.mono (P.values l ∩ A) :=
  P.support.visible_restrict P.mono A _

/-- 定理16.24 の実セル交差のための支持。二つの領域から一つずつ点を取る。 -/
def paired (A B : Set T) : Support K (T × T) where
  v x := (P.support.v x ∩ A) ×ˢ (P.support.v x ∩ B)
  e x := (P.support.e x ∩ A) ×ˢ (P.support.e x ∩ B)
  f x := (P.support.f x ∩ A) ×ˢ (P.support.f x ∩ B)

/-- 定理16.24 の交差の支持は両成分で同じ包含を使える。 -/
private theorem paired_mono (A B : Set T) {C D : Set T} (h : C ⊆ D) :
    (C ∩ A) ×ˢ (C ∩ B) ⊆ (D ∩ A) ×ˢ (D ∩ B) :=
  fun _ e => ⟨⟨h e.1.1,e.1.2⟩,h e.2.1,e.2.2⟩

/-- 定理16.24 の実セル交差。各成分で同じラベルを読む。 -/
def meet (A B : Set T) : Area K (T × T) I where
  support := P.paired A B
  mono := {
    src := fun a => paired_mono A B (P.mono.src a)
    tgt := fun a => paired_mono A B (P.mono.tgt a)
    first := fun g => paired_mono A B (P.mono.first g)
    middle := fun g => paired_mono A B (P.mono.middle g)
    last := fun g => paired_mono A B (P.mono.last g) }
  values l := P.values l ×ˢ P.values l

/-- 定理16.24 の単独の領域でセルを選ぶ条件。 -/
abbrev Seen (C A D : Set T) := ∃ t, t ∈ C ∩ A ∧ t ∈ D

/-- 定理16.24 の和集合ではどちらかの領域で選ばれる。 -/
theorem union_iff (C A B D : Set T) : Seen C (A ∪ B) D ↔ Seen C A D ∨ Seen C B D := by
  constructor
  · rintro ⟨x,⟨hx,ha|hb⟩,hd⟩
    · exact .inl ⟨x,⟨hx,ha⟩,hd⟩
    · exact .inr ⟨x,⟨hx,hb⟩,hd⟩
  · rintro (⟨x,⟨hx,ha⟩,hd⟩ | ⟨x,⟨hx,hb⟩,hd⟩)
    · exact ⟨x,⟨hx,.inl ha⟩,hd⟩
    · exact ⟨x,⟨hx,.inr hb⟩,hd⟩

/-- 定理16.24 の実セル交差は同じセルが両方で選ばれることに等しい。 -/
theorem meet_iff (C A B D : Set T) :
    (∃ t, t ∈ (C ∩ A) ×ˢ (C ∩ B) ∧ t ∈ D ×ˢ D) ↔ Seen C A D ∧ Seen C B D := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,hd,he⟩
    exact ⟨⟨x,hx,hd⟩,y,hy,he⟩
  · rintro ⟨⟨x,hx,hd⟩,y,hy,he⟩
    exact ⟨(x,y),⟨hx,hy⟩,hd,he⟩

end Area

end SHIGURE.Diagnostic.Gluing
