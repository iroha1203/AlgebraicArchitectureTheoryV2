import Formal.SHIGURE.Part5.Transport.MarkedProtocolSolutions

/-!
# 構成14.10b　二段階の宣言制限

## Implementation notes

二つの包含の合成を、経路の自由延長の一意性で一つの制限に戻す。
固定観測の型もこの等式に従って変わるので、各成分ごとの等式とともに
関手全体の一致は異種等式で記す。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable {W : Type u} [Quiver.{u} W] (k : W ⥤q U)

/-- 一辺の計算を全経路に延長する。 -/
theorem paths_comp : paths k ⋙ paths j = paths (k ⋙q j) := by
  apply Paths.lift_unique
  refine Prefunctor.ext (fun _ => rfl) ?_
  intro a b e
  rfl

/-- 恒等のグラフ写像の延長は恒等。 -/
theorem paths_id (V : Type u) [Quiver.{u} V] : paths (𝟭q V) = 𝟭 _ := by
  symm
  apply Paths.lift_unique
  rfl

/-- 経路を指定して図式の制限を表す。 -/
def along (i : Paths U ⥤ Paths V) (O : Paths V ⥤ C) : Over O ⥤ Over (i ⋙ O) :=
  Over.post ((Functor.whiskeringLeft _ _ C).obj i)

/-- 印と状態写像を経路関手で制限する。 -/
def alongStep (i : Paths U ⥤ Paths V) (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    Step O P ⥤ Step (i ⋙ O) P where
  obj x := ⟨(State.pull i O).obj x.src,(State.pull i O).obj x.dst,
    fun a => x.h (i.obj a),fun a => x.mark (i.obj a)⟩
  map f := ⟨(State.pull i O).mapIso f.left,(State.pull i O).mapIso f.right,
    fun a => f.square (i.obj a),fun a => f.points (i.obj a)⟩
  map_id _ := Step.Comparison.ext (Iso.ext ((State.pull i O).map_id _))
    (Iso.ext ((State.pull i O).map_id _))
  map_comp _ _ := Step.Comparison.ext (Iso.ext ((State.pull i O).map_comp _ _))
    (Iso.ext ((State.pull i O).map_comp _ _))

/-- 二段の制限は直接の制限と図式の全比較で一致する。 -/
theorem select_comp (O : Paths V ⥤ C) :
    HEq (select j O ⋙ select k (paths j ⋙ O)) (select (k ⋙q j) O) := by
  change HEq (along (paths k ⋙ paths j) O) (along (paths (k ⋙q j)) O)
  rw [paths_comp]

/-- 同一の自由実行圏を保つと記録は変わらない。 -/
theorem along_id (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    alongStep (𝟭 (Paths V)) O P = 𝟭 _ := rfl

/-- 成分抽出の合成を印と全ての比較において確認する。 -/
theorem steps_comp (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    HEq (steps j O P ⋙ steps k (paths j ⋙ O) P) (steps (k ⋙q j) O P) := by
  change HEq (alongStep (paths k ⋙ paths j) O P) (alongStep (paths (k ⋙q j)) O P)
  rw [paths_comp]

end SHIGURE.Transport.Execution.Marked
