import Formal.SHIGURE.Part5.Geometry.EtaleChangePoint
import Formal.SHIGURE.Part5.Geometry.EtaleConstant

/-!
# 補題D.1　直像層から幾何ファイバーへの評価

## Implementation notes

任意の射 p に対して、定数層の直像を局所定数関数の層で計算する。茎から幾何ファイバーへの写像は各近傍の切断の制限で定める。写像の定義には有限性を使わず、全単射性の証明でのみ有限射に限定する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)
variable {Z : Scheme.{u}} (p : Z ⟶ B) (Λ : Type u) [Ring Λ]

attribute [local instance] hasSheafifyModule

/-- 補題D.1 の定数層の順像を局所定数切断で表したもの。 -/
abbrev direct : Sheaf B.smallEtaleTopology (ModuleCat.{u+1} Λ) :=
  ((change p).sheafPushforwardContinuous _ B.smallEtaleTopology Z.smallEtaleTopology).obj
    (locallyConstantModuleSheaf Z Λ)

/-- 補題D.1 の順像は定数前層の層化から計算した順像と同型。 -/
def directIso :
    ((change p).sheafPushforwardContinuous _ B.smallEtaleTopology Z.smallEtaleTopology).obj
      ((constantSheaf Z.smallEtaleTopology (ModuleCat.{u+1} Λ)).obj
        (ModuleCat.of Λ (ULift.{u+1} Λ))) ≅ direct p Λ :=
  Functor.mapIso _ (constantModuleSheafIso Z Λ)

/-- 補題D.1 の近傍上への引き戻し。幾何点上への引き戻しと順序をそろえる。 -/
abbrev above (U : B.Etale) := (overBase ((change p).obj U)).left

/-- 補題D.1 の幾何ファイバーから近傍上の根スキームへの射。 -/
def fiberTo {U : B.Etale} (y : (lifts x).obj U) : pullback x p ⟶ above p U :=
  (change_isPullback p U).lift (pullback.fst x p ≫ arrow x y) (pullback.snd x p)
    (by rw [Category.assoc, arrow_comp, pullback.condition])

/-- 補題D.1 の近傍に対する射影の計算則。 -/
theorem fiberTo_fst {U : B.Etale} (y : (lifts x).obj U) :
    fiberTo x p y ≫ changeFst p U = pullback.fst x p ≫ arrow x y :=
  (change_isPullback p U).lift_fst _ _ _

/-- 補題D.1 の根スキームに対する射影の計算則。 -/
theorem fiberTo_snd {U : B.Etale} (y : (lifts x).obj U) :
    fiberTo x p y ≫ (overBase ((change p).obj U)).hom = pullback.snd x p :=
  (change_isPullback p U).lift_snd _ _ _

/-- 補題D.1 の近傍への射と細分に沿う射の合成。 -/
theorem fiberTo_map {U V : B.Etale} (f : U ⟶ V) (y : (lifts x).obj U) :
    fiberTo x p y ≫ ((Scheme.Etale.forget Z).map ((change p).map f)).left =
      fiberTo x p ((lifts x).map f y) := by
  apply (change_isPullback p V).hom_ext
  · rw [Category.assoc, ← (change_map_isPullback p f).w, ← Category.assoc, fiberTo_fst,
      fiberTo_fst, arrow_map, Category.assoc]
  · rw [Category.assoc, Over.w, fiberTo_snd, fiberTo_snd]

variable [IsSepClosed Ω]

/-- 補題D.1 の幾何ファイバーへの制限を芽に降ろした加群準同型。 -/
def readFiber : stalk x (direct p Λ).val ⟶
    ModuleCat.of Λ (LocallyConstant ↥(pullback x p) (ULift.{u+1} Λ)) :=
  (point x).presheafFiberDesc (P := (direct p Λ).val)
    (fun U y => ModuleCat.ofHom (LocallyConstant.comapₗ Λ
      ⟨fiberTo x p (U := U) y, (fiberTo x p (U := U) y).continuous⟩)) (by
        intro U V f y
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
        let t : LocallyConstant (above p V) (ULift.{u+1} Λ) := s
        exact congrArg (fun a => t a)
          (congrArg (fun k : pullback x p ⟶ above p V => k z) (fiberTo_map x p f y)))

/-- 補題D.1 の評価の計算則。各近傍からの芽は幾何ファイバーへの制限で読める。 -/
theorem germ_readFiber {U : B.Etale} (y : (lifts x).obj U) :
    germ x (direct p Λ).val U y ≫ readFiber x p Λ =
      ModuleCat.ofHom (LocallyConstant.comapₗ Λ ⟨fiberTo x p y, (fiberTo x p y).continuous⟩) := by
  simp only [germ_eq, readFiber, GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]

end SHIGURE.SmallEtale
