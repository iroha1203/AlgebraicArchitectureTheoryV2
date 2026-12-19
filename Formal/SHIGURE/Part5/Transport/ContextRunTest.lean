import Formal.SHIGURE.Part5.Transport.ContextRun
import Formal.SHIGURE.Part5.Transport.SolutionFiberTest

/-!
# 設定14.9(4)　記録の輸送と出力の比較

## Implementation notes

同じ二記録で葉の値だけを変える。恒等経路との比較は、
記録の成分で可換でも値の成分で失敗し得る。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges
universe u v i k w u' v' i' k' w' u'' v'' i'' k'' w''
noncomputable section
namespace SHIGURE.Transport.Solution

namespace Sample

/-- 二記録のビットを読む入力。 -/
def visible : Stage where
  C := Discrete Bool
  M := Discrete Unit
  P := projection
  a := point
  E := Bool
  t := bit
  V := Set.univ

/-- 同じ記録で値を公開しない場合。 -/
def invisible : Stage := { visible with E := Unit, t := star, V := Set.univ }

/-- すべての記録と同定を保持し、値だけ変える経路。 -/
def relabel (f : Bool → Bool) : Route visible visible :=
  { Route.unit visible with j := f }

/-- 二記録の値を一つにする経路。 -/
def hide : Route visible invisible :=
  ⟨𝟭 _,𝟭 _,Iso.refl projection,Iso.refl _,fun _ => ()⟩

/-- ビットの読み取りを保つ例。 -/
theorem good : (relabel id).Valid :=
  ⟨.leaf fun _ => rfl,fun {_} _ => Set.mem_univ _⟩

/-- 同じ読み取りで出力を反転する経路の不成立。 -/
theorem bad : ¬ (relabel Bool.not).Valid :=
  fun h => Bool.false_ne_true (h.formula.eval_map (solution false).fst)

/-- 値を公開しない輸送の成立。 -/
theorem hide_valid : hide.Valid :=
  ⟨collapse,fun {_} _ => Set.mem_univ _⟩

/-- 二つの経路の記録と端点には同じ比較を指定できる。 -/
def compareWithUnit (f : Bool → Bool) : (relabel f).Comparison (Route.unit visible) :=
  ⟨Iso.refl _,Iso.refl _⟩

/-- 記録と端点が同じでも値によって可換性が変わる。 -/
theorem output_test :
    Route.Commutes (compareWithUnit id) ∧ ¬ Route.Commutes (compareWithUnit Bool.not) :=
  ⟨⟨fun _ => rfl,rfl,fun _ => rfl⟩,fun h => Bool.false_ne_true (h.values true)⟩

/-- 二段の輸送の比較は元の記録での恒等比較から持ち上がる。 -/
def unitThenHide : (relabel id).run good ⋙ hide.run hide_valid ≅ hide.run hide_valid :=
  Stage.liftIso (Iso.refl _) (fun _ => Category.id_comp _)

end Sample
end SHIGURE.Transport.Solution
