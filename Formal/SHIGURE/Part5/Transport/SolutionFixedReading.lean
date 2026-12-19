import Formal.SHIGURE.Part5.Transport.SolutionFixed
import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 定理14.10　解族での固定図式と同定

## Implementation notes

記録に保持した固定同定を許容記録から読み出す。比較後の同定が
各成分で指定の像であるという設定14.9(2) の条件を使い、
解の像での同定と解の間の比較の両方を計算する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : Reading H H')
    {A : Type i} [Category.{k} A] {A' : Type i'} [Category.{k'} A']
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A}
    {Φ' : AdmissibleGroupoid R' H'.Q ⥤ ChangeGroupoid A'} (F : A ⥤ A')
    (κ : r.admitted ⋙ Φ' ≅ Φ ⋙ mapChanges F)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type m} {E' : Type n} {t : Formula (RecordEndpointFiber Φ p a) E}
    {t' : Formula (RecordEndpointFiber Φ' p (F.core.obj a)) E'} {j : E → E'}
    {V : Set E} {V' : Set E'} (h : Formula.Respects (r.marked F κ p a) t t' j)
    (v : Set.MapsTo j V V')

universe b l
variable {K : Type b} [Category.{l} K]
    {X : AdmissibleGroupoid R H.Q ⥤ (K ⥤ A)}
    {X' : AdmissibleGroupoid R' H'.Q ⥤ (K ⥤ A')}
    (e : r.admitted ⋙ X' ≅ X ⋙ (CategoryTheory.Functor.whiskeringRight K A A').obj F)
    (d : K ⥤ A) (α : X ≅ (CategoryTheory.Functor.const _).obj d)
    (α' : X' ≅ (CategoryTheory.Functor.const _).obj (d ⋙ F))
    (fixed : ∀ c k, (α'.hom.app (r.admitted.obj c)).app k =
      (e.hom.app c).app k ≫ F.map ((α.hom.app c).app k))

namespace Reading

include fixed in
/-- 解の像の記録が保持する同定は、固定図式を運んだ自然同型と一致する。 -/
theorem solutions_fixed (x : Fiber t V) :
    α'.app ((r.solutions F κ p a h v).obj x).fst.fst =
      (fixedIdentification r.admitted F e d α).app x.fst.fst := by
  apply Iso.ext
  apply NatTrans.ext
  funext k
  exact (fixed x.fst.fst k).trans
    (fixedIdentification_hom_app r.admitted F e d α x.fst.fst k).symm

include fixed in
/-- 比較射の像に沿って元の固定同定の像までたどる式。 -/
theorem solutions_fixed_map {x y : Fiber t V} (f : x ⟶ y) (k : K) :
    (X'.map ((r.solutions F κ p a h v).map f).fst.fst).app k ≫
        (α'.hom.app ((r.solutions F κ p a h v).obj y).fst.fst).app k =
      (e.hom.app x.fst.fst).app k ≫ F.map ((α.hom.app x.fst.fst).app k) := by
  have hy := r.solutions_fixed F κ p a h v e d α α' fixed y
  exact (congrArg (fun u => (X'.map (r.admitted.map f.fst.fst)).app k ≫ u)
      (NatTrans.congr_app (congrArg Iso.hom hy) k)).trans
    ((fixedIdentification_naturality r.admitted F e d α f.fst.fst k).trans
      (fixedIdentification_hom_app r.admitted F e d α x.fst.fst k))

end Reading
end SHIGURE.Transport.Solution
