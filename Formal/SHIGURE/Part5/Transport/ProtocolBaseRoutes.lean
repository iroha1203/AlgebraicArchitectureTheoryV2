import Formal.SHIGURE.Part5.Transport.ProtocolBaseSquare

/-!
# 構成14.10b　二経路での解の成分

## Implementation notes

解族の二つの引き戻しで記録、端点同定、値、比較を個別に確認する。
端点比較の恒等を消去してから図式の交換式を使う。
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

variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 制限を先に施す経路。 -/
def across : d.Sol p a ⥤ ((target F Q d r).keep j).Sol p
    ((select j (O ⋙ F)).core.obj ((models F O).core.obj a)) :=
  d.solutions j p a ⋙ solutions F η (d.keep j) (regions F j d r)
    (regions_map F η j d r hr) p ((select j O).core.obj a)

/-- 係数変更を先に施す経路。 -/
def down : d.Sol p a ⥤ ((target F Q d r).keep j).Sol p
    ((select j (O ⋙ F)).core.obj ((models F O).core.obj a)) :=
  solutions F η d r hr p a ⋙ (target F Q d r).solutions j p ((models F O).core.obj a)

/-- 許容記録そのものと評価条件付きの値は一致する。 -/
theorem objects (x : d.Sol p a) :
    ((across F η j d r hr p a).obj x).fst.fst = ((down F η j d r hr p a).obj x).fst.fst ∧
    ((across F η j d r hr p a).obj x).snd = ((down F η j d r hr p a).obj x).snd := ⟨rfl,rfl⟩

/-- 交換式の生の比較への適用。 -/
theorem raw_map {x y : Raw O P} (f : x ⟶ y) :
    (raw F η (paths j ⋙ O)).map ((restrict j O P).map f) =
      (restrict j (O ⋙ F) Q).map ((raw F η O).map f) := by
  cases f
  rfl

/-- 残る全ての節の比較射も一致する。 -/
theorem arrows {x y : d.Sol p a} (f : x ⟶ y) :
    ((across F η j d r hr p a).map f).fst.fst.hom =
      ((down F η j d r hr p a).map f).fst.fst.hom :=
  raw_map F η j f.fst.fst.hom

/-- どちらの固定端でも解に付随する同定を保つ。 -/
theorem identification (x : d.Sol p a) :
    ((across F η j d r hr p a).obj x).fst.iso.hom.iso.hom =
      ((down F η j d r hr p a).obj x).fst.iso.hom.iso.hom := by
  let y := (d.solutions j p a).obj x
  let z := (solutions F η d r hr p a).obj x
  have hy := solutions_identification F η (d.keep j) (regions F j d r)
    (regions_map F η j d r hr) p _ y
  have hz := (target F Q d r).solutions_identification j p _ z
  refine eq_of_heq (hy.trans (HEq.trans ?_ hz.symm))
  cases p <;> exact heq_of_eq ((congrArg (models F (paths j ⋙ O)).map
    (eq_of_heq (d.solutions_identification j _ a x))).trans
    (congrArg (select j (O ⋙ F)).map
      (eq_of_heq (solutions_identification F η d r hr _ a x))).symm)

end SHIGURE.Transport.Execution.Marked.Change
