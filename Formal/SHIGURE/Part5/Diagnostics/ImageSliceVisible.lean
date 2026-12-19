import Formal.SHIGURE.Part5.Diagnostics.ImageSlice
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport

/-!
# 構成16.5　支持制限の正方形

## Implementation notes

交差における共通の値をそのまま使い、可視セルの包含を作る。構成16.5 の退化保存は命題16.2 の各セルの座標式から得る。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M K' M' : Cells.{u}} {m : CellMap K M} {n : CellMap K' M'}

variable {T U : Type*} {ρ : T → U} {S : Support K T} {R : Support M U}

/-- 構成16.5 の支持制限に対応する各セルの包含。 -/
def keepVisible (h : S.FaceMono) (A B : Set T) :
    Keep ((S.restrict B).visible (h.restrict B) A) (S.visible h A) where
  v x := ⟨x.val,by obtain ⟨t,ht,ha⟩ := x.property; exact ⟨t,ht.1,ha⟩⟩
  e x := ⟨x.val,by obtain ⟨t,ht,ha⟩ := x.property; exact ⟨t,ht.1,ha⟩⟩
  f x := ⟨x.val,by obtain ⟨t,ht,ha⟩ := x.property; exact ⟨t,ht.1,ha⟩⟩

/-- 構成16.5 の可視セルの包含は出現を保つ。 -/
theorem keepVisible_preserves (h : S.FaceMono) (A B : Set T) :
    (keepVisible h A B).Preserves where
  s _ := rfl
  t _ := rfl
  first _ := rfl
  second _ := rfl
  last _ := rfl

/-- 構成16.5 の支持を保つ制限の例。命題16.2 の支持条件と指定集合の保存を使い、
粗側を B に、細側を標準逆像に制限した比較を元の比較へ送る。 -/
def visibleSlice {A : Set T} {C : Set U} (h : S.FaceMono) (k : R.FaceMono)
    (hs : m.MapsSupport ρ S R) (ha : Set.MapsTo ρ A C) (B : Set U) :
    Slice (m.visibleMap (h.restrict (ρ ⁻¹' B)) (k.restrict B)
      (hs.restrict (Set.mapsTo_preimage ρ B)) ha) (m.visibleMap h k hs ha) :=
  ⟨⟨keepVisible h A (ρ ⁻¹' B), keepVisible k C B⟩, {
  fine := keepVisible_preserves h A (ρ ⁻¹' B)
  coarse := keepVisible_preserves k C B
  v _ := rfl
  e a := by
    apply Option.map_injective Subtype.val_injective
    rw [CellMap.visibleMap_e, Option.map_map]
    exact (m.visibleMap_e _ _ _ _ a).symm
  f a := by
    apply Option.map_injective Subtype.val_injective
    rw [CellMap.visibleMap_f, Option.map_map]
    exact (m.visibleMap_f _ _ _ _ a).symm }⟩

end SHIGURE.Diagnostic.Image
