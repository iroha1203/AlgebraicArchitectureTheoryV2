import Formal.SHIGURE.Part5.Transport.MarkedProtocolEvaluation

/-!
# 構成14.10b　残る頂点での条件付き解族

## Implementation notes

観測位置を包含の逆像で取り、値の写像を対応する射影とする。
元の全ての比較射で不変な観測の組を、両端それぞれの解族に渡す。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Probe
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable (d : Probe O P)

/-- 観測と値条件を残る頂点の共通部分で取る。 -/
def keep : Probe (paths j ⋙ O) P where
  J := (paths j).obj ⁻¹' d.J
  region a := d.region ⟨_,a.property⟩

/-- 残る頂点への値の射影。 -/
def project (x : d.Values) : (d.keep j).Values :=
  fun a => x ⟨(paths j).obj a.val,a.property⟩

/-- 各成分の値条件を保つ。 -/
theorem maps : Set.MapsTo (d.project j) d.condition (d.keep j).condition :=
  fun _ h a => h ⟨(paths j).obj a.val,a.property⟩

/-- 許容性の判定に先立って成立する原始読み取りの交換式。 -/
theorem measure_keep (x : Raw O P) :
    (d.keep j).measure ((restrict j O P).obj x) = d.project j (d.measure x) := rfl

variable (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 比較不変な葉と固定同定の輸送。 -/
theorem respects : Solution.Formula.Respects
    ((reading j O P).marked (select j O) (endpoints j O P) p a)
    (d.formula p a) ((d.keep j).formula p ((select j O).core.obj a)) (d.project j) :=
  .leaf fun x => d.measure_keep j x.fst.obj

/-- 構成14.10b の始域・終域固定の解族。 -/
abbrev Sol := Solution.Fiber (d.formula p a) d.condition

/-- 定理14.10 による protocol 制限の解族関手。 -/
def solutions : d.Sol p a ⥤ (d.keep j).Sol p ((select j O).core.obj a) :=
  (reading j O P).solutions (select j O) (endpoints j O P) p a (d.respects j p a) (d.maps j)

/-- 解の値は残る位置への射影。 -/
theorem solutions_value (x : d.Sol p a) :
    ((d.solutions j p a).obj x).snd.as.val = d.project j x.snd.as.val := rfl

/-- 解の印と木の全記録を保った制限。 -/
theorem solutions_record (x : d.Sol p a) :
    ((d.solutions j p a).obj x).fst.fst.obj = (restrict j O P).obj x.fst.fst.obj := rfl

/-- 解の比較は主要成分と各段階の全てに制限を施す。 -/
theorem solutions_map {x y : d.Sol p a} (f : x ⟶ y) :
    ((d.solutions j p a).map f).fst.fst.hom = (restrict j O P).map f.fst.fst.hom := rfl

end SHIGURE.Transport.Execution.Marked.Probe
