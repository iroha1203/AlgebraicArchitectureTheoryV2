import Formal.SHIGURE.Part5.Transport.MarkedProtocolAlong

/-!
# 構成14.10b　補助記録とパラメータの制限の合成

## Implementation notes

補助記録の任意の形に対する恒等と合成を証明する。
パラメータと値の射影については観測条件を使わず頂点の抽出を二度適用する。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
namespace Tree
variable {A : Type v} {B : Type v'} {D : Type u}
    [Groupoid.{w} A] [Groupoid.{w'} B] [Groupoid.{m} D]

/-- 節に恒等関手を施しても比較を含めて元の木が得られる。 -/
theorem map_id (A : Type v) [Groupoid.{w} A] : map (𝟭 A) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  cases f
  rfl

/-- 各節での合成。 -/
theorem map_comp (F : A ⥤ B) (G : B ⥤ D) : map F ⋙ map G = map (F ⋙ G) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  cases f
  rfl

end Tree
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable {W : Type u} [Quiver.{u} W] (k : W ⥤q U)

/-- 二段の記録と全節の比較は直接の制限と等しい。 -/
theorem restrict_comp (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    HEq (restrict j O P ⋙ restrict k (paths j ⋙ O) P) (restrict (k ⋙q j) O P) := by
  refine HEq.trans (heq_of_eq (Tree.map_comp (steps j O P) (steps k (paths j ⋙ O) P))) ?_
  change HEq (Tree.map (alongStep (paths k ⋙ paths j) O P)) (Tree.map (alongStep (paths (k ⋙q j)) O P))
  rw [paths_comp]

/-- 恒等の制限は全記録を保つ。 -/
theorem restrict_id (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    HEq (restrict (𝟭q V) O P) (𝟭 (Raw O P)) := by
  change HEq (Tree.map (alongStep (paths (𝟭q V)) O P)) _
  rw [paths_id]
  exact heq_of_eq (Tree.map_id _)

/-- 恒等規則のパラメータを経路関手で制限する。 -/
def alongStart (i : Paths U ⥤ Paths V) (x : Start O P) : Start (i ⋙ O) P :=
  ⟨(along i O).obj x.1,fun a => x.2 (i.obj a)⟩

/-- 二段のパラメータの制限。合成規則のパラメータは常に単元。 -/
theorem start_comp (x : Start O P) : HEq (start k (start j x)) (start (k ⋙q j) x) := by
  change HEq (alongStart (paths k ⋙ paths j) x) (alongStart (paths (k ⋙q j)) x)
  rw [paths_comp]

/-- 観測値の二段の射影は直接の射影に一致する。 -/
theorem project_comp (d : Probe O P) (x : d.Values) :
    HEq ((d.keep j).project k (d.project j x)) (d.project (k ⋙q j) x) := HEq.rfl

end SHIGURE.Transport.Execution.Marked
