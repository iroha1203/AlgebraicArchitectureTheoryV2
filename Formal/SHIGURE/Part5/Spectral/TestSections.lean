import Formal.SHIGURE.Part5.Spectral.TestRoots
import Formal.SHIGURE.Part5.Geometry.EtaleFiber

/-!
# 定理D.8・16.32　試験スキーム上の切断の前層

## Implementation notes

小 site の順像の切断と同じ係数宇宙を使い、試験射に沿う局所定数関数の引き戻しを
根スキームの遷移射で計算する。局所の層を選んで貼り合わせる際の同型の選択を避ける。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
  (Λ : Type u) [Ring Λ]

/-- 定理D.8 で降下させる切断の前層。診断係数は基礎環から独立。 -/
abbrev sections : P.FullSubcategoryᵒᵖ ⥤ ModuleCat.{u+1} Λ where
  obj Y := ModuleCat.of Λ (LocallyConstant ((roots p hp).obj Y.unop) (ULift.{u+1} Λ))
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ Λ
    ⟨(roots p hp).map f.unop, ((roots p hp).map f.unop).continuous⟩)
  map_id Y := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
    change s ((roots p hp |>.map (𝟙 Y.unop)) z) = s z
    rw [(roots p hp).map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
    change s (((roots p hp).map (g.unop ≫ f.unop)) z) =
      s (((roots p hp).map f.unop) (((roots p hp).map g.unop) z))
    rw [Functor.map_comp]
    rfl

/-- 定理D.8 の試験射に沿う制限を根スキームの点で評価した式。 -/
theorem sections_map {X Y : P.FullSubcategory} (f : X ⟶ Y)
    (s : LocallyConstant ((roots p hp).obj Y) (ULift.{u+1} Λ)) (z : (roots p hp).obj X) :
    (sections p hp Λ).map f.op s z = s ((roots p hp).map f z) := rfl

end SHIGURE.Diagnostic.Tests
