import Formal.SHIGURE.Part5.Transport.ContextExample
import Formal.SHIGURE.Part5.Transport.ContextChange

/-!
# 設定14.9(4)　二文脈での読み取り

## Implementation notes

すべての記録および比較をそのまま運び、値の変更だけを独立に指定する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.Varying

/-- 族の各対象で恒等関手を取る比較。 -/
def same {B : Type} [Category.{0} B] (A : Pseudofunctor (LocallyDiscrete B) Cat.{0,0}) :
    FamilyComparison A A where
  app _ := 𝟭 _
  naturality _ := Iso.refl _
  unit _ _ := by simp
  composition _ _ _ := by simp

/-- 文脈ごとにビットの値の写像を指定する。 -/
def action (p : EndpointChoice) (j : Codiscrete Bool → Bool → Bool) :
    Change (system p) (system p) where
  r := same _
  m := same _
  κ _ := Iso.refl _
  δ _ := Iso.refl _
  j := j

/-- 一方の文脈だけでビットを反転する。 -/
def switch (a : Codiscrete Bool) : Bool → Bool := if a.as then Bool.not else id

/-- 制限と可換な場合と、記録の比較だけでは値の可換性が従わない場合。 -/
theorem test (p : EndpointChoice) {a b : Codiscrete Bool} (f : a ⟶ b) :
    Route.Commutes ((action p (fun _ => id)).square (read p) (read p) f) ∧
    ¬ Route.Commutes ((action p switch).square (read p) (read p)
      (a := ⟨false⟩) (b := ⟨true⟩) ()) :=
  ⟨⟨fun _ => point_ext _ _, point_ext _ _,fun _ => rfl⟩,
    fun h => Bool.false_ne_true (h.values true)⟩

end SHIGURE.Transport.Solution.Varying
