import Formal.SHIGURE.Part5.Transport.ContextColorGrid
import Formal.SHIGURE.Part5.Transport.ContextGrid
import Formal.SHIGURE.Part5.Transport.ContextExampleChange

/-!
# 定理14.10　色の変更を同じ意味射へ送る例

## Implementation notes

両方の文脈の記録に同じ意味射を付ける。非厳密な原始比較が
許容記録上でも元の比較のまま使われることを確認する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.TwoColors
open Varying

/-- 一点での変更の比較は一意。 -/
theorem unique {x y : ChangeGroupoid (Discrete Unit)} (f g : x ⟶ y) : f = g := by
  apply Core.hom_ext
  ext <;> exact Subsingleton.elim _ _

/-- 色とビットを忘れた意味射。 -/
def meaning : FamilyComparison (semanticRuleFamily vertical.records) (changeFamily models) where
  app _ := (Functor.const _).obj arrow
  naturality _ := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => unique _ _)
  unit _ _ := unique _ _
  composition _ _ _ := unique _ _

/-- 記録に色の比較を持つ系。 -/
def system (p : EndpointChoice) : System (Codiscrete Bool) :=
  Reading.inputs (H := fun _ => rule) vertical.records meaning p fixed (⊤ : Subfunctor bits)

/-- 色を変える原始比較を解族の入力に渡す。 -/
def action (p : EndpointChoice) : Change (system p) (system p) :=
  grid.change meaning meaning p fixed fixed (⊤ : Subfunctor bits) (⊤ : Subfunctor bits)
    (same models) (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => unique _ _))
    (fun _ => Iso.refl _) (fun _ => id)

/-- 生成されない記録における原始比較も、二文脈間で用いられる。 -/
theorem retained (p : EndpointChoice) :
    (((action p).r.naturality (a := ⟨false⟩) (b := ⟨true⟩) ()).hom.app
      (show AdmissibleGroupoid data rule.Q from ⟨blank,Set.mem_univ blank⟩)).hom =
      (colors true false blank).hom := rfl

end SHIGURE.Transport.Solution.TwoColors
