import Formal.SHIGURE.Part5.Transport.CompositionAdmitted

/-!
# 定理14.10　両段階の評価条件と固定端を独立に選んだ場合

## Implementation notes

条件付き解の二つの固定対象や評価式が異なっても、同じ許容記録の
合成比較に渡せる。各段階で解を運んだ対の中間同定を明示する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Composition
open SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : Solution.Reading H H')
    {A : Type i} [Category.{k} A] {A' : Type i'} [Category.{k'} A']
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A}
    {Φ' : AdmissibleGroupoid R' H'.Q ⥤ ChangeGroupoid A'} (F : A ⥤ A')
    (κ : r.admitted ⋙ Φ' ≅ Φ ⋙ mapChanges F)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type m} {E' : Type n} {t : Solution.Formula (RecordEndpointFiber Φ p a) E}
    {t' : Solution.Formula (RecordEndpointFiber Φ' p (F.core.obj a)) E'} {j : E → E'}
    {V : Set E} {V' : Set E'} (h : Formula.Respects (r.marked F κ p a) t t' j)
    (v : Set.MapsTo j V V')

universe m' n'

/-- 各段階の解と中間の同定から合成可能な対を取り出す。 -/
def separate {p q : EndpointChoice} {a b : ModelGroupoid A}
    {E : Type m} {D : Type m'} {t : Solution.Formula (RecordEndpointFiber Φ p a) E}
    {s : Solution.Formula (RecordEndpointFiber Φ q b) D} {V : Set E} {U : Set D}
    (x : Fiber t V) (y : Fiber s U)
    (e : (Φ ⋙ target A).obj x.fst.fst ≅ (Φ ⋙ source A).obj y.fst.fst) : Pair Φ :=
  ⟨x.fst.fst,y.fst.fst,e⟩

variable (q : EndpointChoice) (b : ModelGroupoid A)
    {D : Type m'} {D' : Type n'} {s : Solution.Formula (RecordEndpointFiber Φ q b) D}
    {s' : Solution.Formula (RecordEndpointFiber Φ' q (F.core.obj b)) D'} {l : D → D'}
    {U : Set D} {U' : Set D'} (k : Formula.Respects (r.marked F κ q b) s s' l)
    (u : Set.MapsTo l U U') (x : Fiber t V) (y : Fiber s U)
    (e : (Φ ⋙ target A).obj x.fst.fst ≅ (Φ ⋙ source A).obj y.fst.fst)

/-- 二つの解族関手の像を運ばれた同定で結んだ対は、合成比較の対と一致する。 -/
theorem separate_map :
    (both r.admitted F κ).obj (separate x y e) =
      separate ((r.solutions F κ p a h v).obj x) ((r.solutions F κ q b k u).obj y)
        ((r.endpoint F κ .target).app x.fst.fst ≪≫ F.core.mapIso e ≪≫
          ((r.endpoint F κ .source).app y.fst.fst).symm) := rfl

/-- 固定端も値の型も異なる二段階の証人を両経路で比較する。 -/
theorem separate_witnesses :
    witnesses H' ((multiply Φ ⋙ joinedMap r.admitted F κ).obj (separate x y e)) =
      (W.map r.θ (H.witness y.fst.fst.obj),W.map r.θ (H.witness x.fst.fst.obj)) ∧
    witnesses H' ((both r.admitted F κ ⋙ multiply Φ').obj (separate x y e)) =
      (W.map r.θ (H.witness y.fst.fst.obj),W.map r.θ (H.witness x.fst.fst.obj)) :=
  ⟨witnesses_after r F κ ((multiply Φ).obj (separate x y e)),
    witnesses_before r F κ (separate x y e)⟩

end SHIGURE.Transport.Composition
