import Formal.SHIGURE.Part5.Transport.MateFormula
import Mathlib.CategoryTheory.Category.Preorder

/-!
# 定理15.2　二点の順序圏における可逆な成分と非可逆な成分

## Implementation notes

左辺と上辺は恒等、右辺と下辺には下端への定値関手を取る。順方向の比較は恒等でも、生成された比較は上端への射となる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Beck.OrderExample

/-- 常に下端を取る順方向。 -/
def low : Bool ⥤ Bool := (CategoryTheory.Functor.const Bool).obj false

/-- 常に上端を取る右随伴。 -/
def high : Bool ⥤ Bool := (CategoryTheory.Functor.const Bool).obj true

/-- 下端からの一意な射と上端への一意な射による随伴。 -/
def adj : low ⊣ high where
  unit := { app X := homOfLE (show X ≤ true by cases X <;> decide)
            naturality := fun _ _ _ => Subsingleton.elim _ _ }
  counit := { app X := homOfLE (show false ≤ X by cases X <;> decide)
              naturality := fun _ _ _ => Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

/-- 上辺と左辺を恒等にしたときの生成比較。 -/
def comparison : direct (𝟭 Bool) (𝟭 Bool) ⟶ via low high :=
  generated (Adjunction.id) adj (Iso.refl ((𝟭 Bool) ⋙ low))

/-- 上端では可逆である。 -/
theorem upper : IsIso (comparison.app true) := by
  have e : comparison.app true = 𝟙 true := Subsingleton.elim _ _
  rw [e]
  infer_instance

/-- 下端では生成比較の逆が存在しない。 -/
theorem lower : ¬ IsIso (comparison.app false) := by
  intro h
  have e : true ≤ false := leOfHom (inv (comparison.app false))
  exact (by decide : ¬ true ≤ false) e

end SHIGURE.Transport.Beck.OrderExample
