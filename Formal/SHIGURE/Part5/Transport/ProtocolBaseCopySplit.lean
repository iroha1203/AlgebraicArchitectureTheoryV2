import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyComp

/-!
# 構成14.10b　観測付き図式の同時分裂

## Implementation notes

定義4.1 の構造全体の定数実現を、図式の操作と観測の可換正方形で記述する。
第2章の protocol の Law を満たす native 図式を各片ごとに選ぶ。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {I : Type v} [Category.{w} I]
    {O : I ⥤ ZariskiSheaf X}

/-- 元の写像を点ごとに適用する定数実現。 -/
def labels (X : Scheme.{u}) : Type u ⥤ ZariskiSheaf X where
  obj := constantCarrier X
  map h := constantCarrierMap X h
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- 一つの片で状態と固定値の全操作を同時に定数化し、観測の正方形を保つ表示。 -/
structure Chart (A : Over O) (f : Y ⟶ X) where
  /-- 片の上での native な観測対象。 -/
  values : I ⥤ Type u
  /-- 全ての操作と観測を備えた native モデル。 -/
  native : Over values
  /-- 状態操作を同時に保つ表示。 -/
  state : A.left ⋙ pull f ≅ native.left ⋙ labels Y
  /-- 固定値の操作を同時に保つ表示。 -/
  value : O ⋙ pull f ≅ values ⋙ labels Y
  /-- 表示は各観測と整合する。 -/
  square : ∀ a, (pull f).map (A.hom.app a) ≫ value.hom.app a =
    state.hom.app a ≫ (labels Y).map (native.hom.app a)

/-- 第4章の複製実現に属する観測付き図式。 -/
def split (O : I ⥤ ZariskiSheaf X) : ObjectProperty (Over O) :=
  fun A => ∃ C : Scheme.OpenCover.{u,u} X, ∀ i : C.I₀, Nonempty (Chart A (C.f i))

/-- 定数実現は任意の各片で同じ表示を持つ。 -/
def constantChart {N : I ⥤ Type u} (M : Over N) (f : Y ⟶ X) :
    Chart ((Over.post ((Functor.whiskeringRight _ _ _).obj (labels X))).obj M) f where
  values := N
  native := M
  state := Iso.refl _
  value := Iso.refl _
  square _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- 定数実現の全てが局所分裂する。 -/
theorem constant_split {N : I ⥤ Type u} (M : Over N) :
    split (N ⋙ labels X) ((Over.post ((Functor.whiskeringRight _ _ _).obj (labels X))).obj M) :=
  ⟨X.affineCover,fun _ => ⟨constantChart M _⟩⟩

end SHIGURE.Transport.Execution.Marked.Change.Copy
