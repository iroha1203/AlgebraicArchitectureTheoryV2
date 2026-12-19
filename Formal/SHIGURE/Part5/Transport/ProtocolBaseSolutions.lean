import Formal.SHIGURE.Part5.Transport.ProtocolBaseValues

/-!
# 構成14.10b　係数変更に沿う両固定端の解族

## Implementation notes

観測の各部分集合の保存性を用い、定理14.10 を適用する。
固定の同定の像を、実際の観測付き図式の係数変更で計算する。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

variable (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 係数変更が運ぶ原始読み取り。 -/
theorem respects : Solution.Formula.Respects
    ((reading F η O).marked (models F O) (endpoints F η O) p a)
    (d.formula p a) ((target F Q d r).formula p ((models F O).core.obj a))
    (values F η d r) :=
  .leaf fun x => measure F η d r x.fst.obj

/-- 観測値の各条件が保たれるときの解族関手。 -/
def solutions : d.Sol p a ⥤ (target F Q d r).Sol p ((models F O).core.obj a) :=
  (reading F η O).solutions (models F O) (endpoints F η O) p a
    (respects F η d r p a) (maps F η d r hr)

/-- 係数変更による各解の評価値の計算。 -/
theorem solutions_value (x : d.Sol p a) :
    ((solutions F η d r hr p a).obj x).snd.as.val = values F η d r x.snd.as.val := rfl

/-- 係数変更による同定の計算。 -/
theorem solutions_identification (x : d.Sol p a) :
    HEq ((solutions F η d r hr p a).obj x).fst.iso.hom.iso.hom
      ((models F O).map x.fst.iso.hom.iso.hom) := by
  cases p <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- 各段の比較への作用。 -/
theorem solutions_map {x y : d.Sol p a} (f : x ⟶ y) :
    ((solutions F η d r hr p a).map f).fst.fst.hom =
      (raw F η O).map f.fst.fst.hom := rfl

end SHIGURE.Transport.Execution.Marked.Change
