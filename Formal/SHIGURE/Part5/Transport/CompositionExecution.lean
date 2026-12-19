import Formal.SHIGURE.Part5.Transport.CompositionWords

/-!
# 定理14.10　状態と語を持つ意味圏

## Implementation notes

第7章の部分操作系の射を、語の翻訳と状態写像を持つ前向きの
シミュレーションとする。変化する型に対して語を代入し、
合成射の定義域と値は定理7.2 で確認する。
-/

open CategoryTheory SHIGURE.SemanticChanges
universe u v i k
noncomputable section
namespace SHIGURE.Transport.Composition

/-- 型付き操作と言語、状態、部分的な作用。 -/
structure Machine where
  /-- 状態の型名。 -/
  sort : Type u
  /-- 型の間の生成辺。 -/
  [graph : Quiver.{u} sort]
  /-- 生成辺の作用。 -/
  system : PartialSystem sort

attribute [instance] Machine.graph

namespace Machine

/-- 式(7.1) の実行を保つ方向の射。 -/
structure Simulation (X Y : Machine.{u}) where
  /-- 空語も許す翻訳。 -/
  translation : WordTranslation X.sort Y.sort
  /-- 状態の成分。 -/
  state : StateMap translation X.system Y.system
  /-- 実行可能性と実行値を保つ。 -/
  forward : ForwardSimulation state

variable {X Y Z : Machine.{u}}

/-- 翻訳と各状態の像で射を同定する。 -/
theorem Simulation.ext {f g : Simulation X Y}
    (words : f.translation = g.translation)
    (states : ∀ s x, HEq (f.state.mapState s x) (g.state.mapState s x)) : f = g := by
  obtain ⟨a,f,h⟩ := f
  obtain ⟨b,g,k⟩ := g
  change a = b at words
  subst b
  have e : f = g := StateMap.ext (fun s x => eq_of_heq (states s x))
  subst g
  rfl

/-- 状態も語も変えない。 -/
def stay (X : Machine.{u}) : Simulation X X where
  translation := WordTranslation.identity X.sort
  state := ⟨fun _ => id⟩
  forward := by
    intro s t e x hx
    have run : X.system.run e.toPath x = X.system.step e x := by
      simp [Quiver.Hom.toPath,PartialSystem.run]
    change ∃ h : (X.system.run e.toPath x).Dom,
      (X.system.step e x).get hx = (X.system.run e.toPath x).get h
    rw [run]
    exact ⟨hx,rfl⟩

/-- 二段の翻訳と状態写像を合成し、各辺の翻訳語に定理7.2 を適用する。 -/
def follow (f : Simulation X Y) (g : Simulation Y Z) : Simulation X Z where
  translation := f.translation.comp g.translation
  state := f.state.comp g.state
  forward := by
    intro s t e x hx
    obtain ⟨hy,he⟩ := f.forward e x hx
    refine ⟨run_dom_forward g.state g.forward (f.translation.onEdge e) _ hy,?_⟩
    exact (congrArg (g.state.mapState _) he).trans
      (run_value g.state g.forward (f.translation.onEdge e) _ hy)

/-- 恒等翻訳による語の代入。 -/
theorem unchanged {V : Type u} [Quiver.{u} V] {s t : V} (q : Quiver.Path s t) :
    (WordTranslation.identity V).word q = q := by
  induction q with
  | nil => rfl
  | cons q e ih => rw [WordTranslation.word,ih]; rfl

/-- 語代入の結合則と状態写像の合成から得る意味圏。 -/
instance category : Category.{u} Machine.{u} where
  Hom := Simulation
  id := stay
  comp := follow
  id_comp f := by
    refine Simulation.ext (translation_ext (fun _ => rfl) ?_) (fun _ _ => HEq.rfl)
    intro s t e
    exact heq_of_eq (Quiver.Path.nil_comp (f.translation.onEdge e))
  comp_id f := by
    refine Simulation.ext (translation_ext (fun _ => rfl) ?_) (fun _ _ => HEq.rfl)
    intro s t e
    exact heq_of_eq (unchanged (f.translation.onEdge e))
  assoc f g h := Simulation.ext (translation_assoc f.translation g.translation h.translation)
    (fun _ _ => HEq.rfl)

end Machine
end SHIGURE.Transport.Composition
