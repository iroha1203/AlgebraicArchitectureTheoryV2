import Formal.SHIGURE.Part5.Transport.CompositionTransport
import Mathlib.CategoryTheory.Types.Basic

/-!
# 定理14.10　同じ二辺と異なるつなぎ目

## Implementation notes

二点の恒等変更を表す二つの記録に対して、中間の同定だけを変える。
合成後も二つの記録と同定の効果が残ることを検査する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Composition.Switch

/-- ビットを証人として保持した恒等変更。 -/
def arrows : Discrete Bool ⥤ ChangeGroupoid (Type) :=
  (Functor.const _).obj (change _ (𝟙 Bool))

/-- 二点の交換。 -/
def flip : Bool ≅ Bool :=
  Equiv.toIso (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)

/-- 偽の記録の後に真の記録を指定された同定で貼る。 -/
def pair (e : Bool ≅ Bool) : Pair arrows :=
  ⟨.mk false,.mk true,Core.isoMk e⟩

/-- 両端の比較は恒等とする。 -/
def same : 𝟭 _ ⋙ arrows ≅ arrows ⋙ mapChanges (𝟭 _) := Iso.refl _

/-- 二つの記録と交換の効果を同時に検査する。 -/
theorem kept :
    ((multiply arrows).obj ((both _ _ same).obj (pair flip))).fst.fst.as = false ∧
    ((multiply arrows).obj ((both _ _ same).obj (pair flip))).fst.snd.as = true ∧
    ((multiply arrows).obj ((both _ _ same).obj (pair flip))).snd.of.hom false = true :=
  ⟨rfl,rfl,rfl⟩

/-- 中間同定を恒等に置き換えると合成射は異なる。 -/
theorem dropping_glue :
    composite arrows (pair (Iso.refl _)) ≠ composite arrows (pair flip) :=
  fun h => Bool.false_ne_true (congrArg (fun f : Bool ⟶ Bool => f false) h)

end SHIGURE.Transport.Composition.Switch
