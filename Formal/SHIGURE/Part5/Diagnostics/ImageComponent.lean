import Formal.SHIGURE.Part5.Diagnostics.Cells

/-!
# 構成16.5　持ち上げの連結成分

## Implementation notes

辺で結ばれるという関係による商を取る。辺の向きは商での等式によって忘れ、ループや平行辺の存在は許す。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable (K : Cells.{u})

/-- 構成16.5 で使う有限セル系の連結成分。 -/
def Component := Quot (fun x y : K.V => ∃ a, K.s a = x ∧ K.t a = y)

/-- 構成16.5 の頂点から成分への標準射。 -/
def part (x : K.V) : Component K := Quot.mk _ x

/-- 構成16.5 の各成分は頂点で表される。 -/
theorem part_surjective : Function.Surjective (part K) :=
  fun x => Quot.exists_rep x

/-- 構成16.5 の有限セル系では成分集合も有限。 -/
instance finite_component : Finite (Component K) := Finite.of_surjective _ (part_surjective K)

/-- 構成16.5 の辺で結ばれた頂点の成分は等しい。 -/
theorem part_edge (a : K.E) : part K (K.s a) = part K (K.t a) :=
  Quot.sound ⟨a,rfl,rfl⟩

/-- 構成16.5 で成分上の写像を作る。辺の両端での一致だけを確認すればよい。 -/
def onComponent {A : Type*} (g : K.V → A) (h : ∀ a, g (K.s a) = g (K.t a)) :
    Component K → A :=
  Quot.lift g (by rintro _ _ ⟨a,rfl,rfl⟩; exact h a)

/-- 構成16.5 の成分に降ろした写像を代表頂点で計算する。 -/
theorem onComponent_part {A : Type*} (g : K.V → A) (h : ∀ a, g (K.s a) = g (K.t a))
    (x : K.V) : onComponent K g h (part K x) = g x := rfl

end SHIGURE.Diagnostic.Image
