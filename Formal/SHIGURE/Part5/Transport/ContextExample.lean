import Formal.SHIGURE.Part5.Transport.ContextSystem
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# 設定14.9(4)　二文脈の二記録

## Implementation notes

二つの文脈の間にどちら向きにも射を置く。意味射は恒等で、
その二通りの記録を区別する。底の非恒等射にも比較条件が生じる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.Varying

/-- 二文脈に共通の記録と値。 -/
abbrev bits : Codiscrete Bool ⥤ Type := (Functor.const _).obj Bool

/-- 意味圏の対象は一つ。 -/
abbrev models := discreteValueFamily ((Functor.const (Codiscrete Bool)).obj Unit)

/-- 意味射は常にこの恒等射。 -/
def arrow : ChangeGroupoid (Discrete Unit) := change _ (𝟙 (Discrete.mk ()))

/-- 意味射の比較の一意性。 -/
private theorem change_ext {x y : ChangeGroupoid (Discrete Unit)} (f g : x ⟶ y) : f = g := by
  apply Core.hom_ext
  ext <;> exact Subsingleton.elim _ _

/-- 各記録の意味射を与える。 -/
def meaning : FamilyComparison (discreteValueFamily bits) (changeFamily models) where
  app _ := (Functor.const _).obj arrow
  naturality _ := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => change_ext _ _)
  unit _ _ := change_ext _ _
  composition _ _ _ := change_ext _ _

/-- 端点間の比較の一意性。 -/
theorem point_ext {x y : ModelGroupoid (Discrete Unit)} (f g : x ⟶ y) : f = g :=
  Core.hom_ext (Subsingleton.elim _ _)

/-- 両方の文脈で同じ端点を固定する。 -/
def fixed : FamilyComparison (terminalGroupoidFamily (B := Codiscrete Bool))
    (modelComparisonFamily models) where
  app _ := (Functor.const _).obj (⟨.mk ()⟩ : ModelGroupoid (Discrete Unit))
  naturality _ := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => point_ext _ _)
  unit _ _ := point_ext _ _
  composition _ _ _ := point_ext _ _

/-- 始域または終域を固定した二点の系。 -/
def system (p : EndpointChoice) : System (Codiscrete Bool) where
  R := discreteValueFamily bits
  invertible _ := inferInstanceAs (IsGroupoid (Discrete Bool))
  A := models
  Φ := meaning
  p := p
  fixed := fixed
  E := bits
  V := ⊤

/-- 原始読み取りは記録のビット。 -/
def read (p : EndpointChoice) : (system p).Tests :=
  fun _ => .leaf (Limits.CategoricalPullback.π₁ _ _)

/-- 二つの向きの制限がともに葉の値を保つ。 -/
theorem preserves (p : EndpointChoice) {a b : Codiscrete Bool} (f : a ⟶ b) :
    Formula.Respects ((system p).move (read p) f).marked
      (read p a) (read p b) ((system p).E.map f) :=
  .leaf fun _ => rfl

end SHIGURE.Transport.Solution.Varying
