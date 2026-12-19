import Formal.SHIGURE.Part5.Diagnostics.RenameChain

/-!
# 定理16.22　支持の逆像と可視セルの恒等対応

## Implementation notes

異なる reading の支持を直接等置すると型が合わない。可視部分系の支持を粗い側の同じセル名で読み、名前を変えない全単射を Rename に渡す。これで零ホモトピーを持つ鎖同型を使える。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K : Cells.{u}} {T : Type v} {F : Type w} {U : Support K T} {W : Support K F}

/-- 定理16.22 の細分で取る支持。全ての次数で同じ写像の逆像を使う。 -/
def inverseSupport (U : Support K T) (ρ : F → T) : Support K F where
  v x := ρ ⁻¹' U.v x
  e x := ρ ⁻¹' U.e x
  f x := ρ ⁻¹' U.f x

/-- 定理16.22 の細分の各次数の逆像公式。 -/
theorem inverseSupport_eq (U : Support K T) (ρ : F → T) :
    (∀ x, (inverseSupport U ρ).v x = ρ ⁻¹' U.v x) ∧
    (∀ x, (inverseSupport U ρ).e x = ρ ⁻¹' U.e x) ∧
    (∀ x, (inverseSupport U ρ).f x = ρ ⁻¹' U.f x) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- 定理16.22 の細分での face 単調性は粗い側から従う。 -/
theorem inverse_mono (hu : U.FaceMono) (ρ : F → T) : (inverseSupport U ρ).FaceMono where
  src x := Set.preimage_mono (hu.src x)
  tgt x := Set.preimage_mono (hu.tgt x)
  first x := Set.preimage_mono (hu.first x)
  middle x := Set.preimage_mono (hu.middle x)
  last x := Set.preimage_mono (hu.last x)

/-- 定理16.22 の全射による逆像は可視性を保存し反映する。 -/
theorem inverse_visible {ρ : F → T} (h : Function.Surjective ρ) (A B : Set T) :
    (∃ t, t ∈ B ∧ t ∈ A) ↔ ∃ t, t ∈ ρ ⁻¹' B ∧ t ∈ ρ ⁻¹' A := by
  constructor
  · rintro ⟨t,ht,ha⟩
    obtain ⟨y,rfl⟩ := h t
    exact ⟨y,ht,ha⟩
  · rintro ⟨y,hy,ha⟩
    exact ⟨ρ y,hy,ha⟩

/-- 定理16.22 の支持の比較用に、可視なセルで元の名前の支持を読む。 -/
def inherited (U : Support K T) (hw : W.FaceMono) (A : Set F) :
    Support (W.visible hw A) T where
  v x := U.v x.val
  e x := U.e x.val
  f x := U.f x.val

/-- 定理16.22 の可視セルの粗支持の三つの計算式。 -/
theorem inherited_eq (U : Support K T) (hw : W.FaceMono) (A : Set F) :
    (∀ x, (inherited U hw A).v x = U.v x.val) ∧
    (∀ x, (inherited U hw A).e x = U.e x.val) ∧
    (∀ x, (inherited U hw A).f x = U.f x.val) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- 定理16.22 の支持を逆像とする細分。全射性により同じセル名が両側で可視。 -/
def inverseNames (hu : U.FaceMono) {ρ : F → T} (h : Function.Surjective ρ) (A : Set T) :
    Rename (inherited U hu A) (inherited U (inverse_mono hu ρ) (ρ ⁻¹' A)) where
  v := Equiv.subtypeEquivRight fun x => inverse_visible h A (U.v x)
  e := Equiv.subtypeEquivRight fun x => inverse_visible h A (U.e x)
  f := Equiv.subtypeEquivRight fun x => inverse_visible h A (U.f x)
  src _ := rfl
  tgt _ := rfl
  first _ := rfl
  middle _ := rfl
  last _ := rfl
  vertex _ := rfl
  edge _ := rfl
  face _ := rfl

/-- 定理16.22 の全射による細分の同型は各次元でセルの名前を保つ。 -/
theorem inverseNames_val (hu : U.FaceMono) {ρ : F → T} (h : Function.Surjective ρ)
    (A : Set T) :
    (∀ x, ((inverseNames hu h A).v x).val = x.val) ∧
    (∀ x, ((inverseNames hu h A).e x).val = x.val) ∧
    (∀ x, ((inverseNames hu h A).f x).val = x.val) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end SHIGURE.Diagnostic.Deformation
