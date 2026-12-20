import Formal.SHIGURE.Part5.Spectral.TestLocal
import Formal.SHIGURE.Part5.Geometry.RootTransitionComp

/-!
# 定理D.8・16.32　試験圏上の根スキームの関手

## Implementation notes

根スキームの遷移射は幾何点の写像だけでは決まらないため、補題D.6 の根代数の射を用いる。
恒等則と合成則には係数の自然性だけを使う。モニック性は後で有限性を得る際に使う。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)

/-- 定理D.8 で任意の試験射が定める根スキームの遷移射。 -/
def move {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    RootFamily.scheme X.obj.base.toSpecΓ (p X) ⟶ RootFamily.scheme Y.obj.base.toSpecΓ (p Y) :=
  RootFamily.transition f.hom.base.appTop.hom f.hom.base
    (Scheme.toSpecΓ_naturality f.hom.base).symm (hp f)

/-- 定理D.8 の恒等射は、根の重複度によらず根スキームの恒等射に移る。 -/
theorem move_id (Y : P.FullSubcategory) : move p hp (𝟙 Y) = 𝟙 _ :=
  RootFamily.transition_id _ _

/-- 定理D.8 の三重の重なりでの遷移射の合成。 -/
theorem move_comp {X Y Z : P.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    move p hp f ≫ move p hp g = move p hp (f ≫ g) :=
  RootFamily.transition_comp g.hom.base.appTop.hom g.hom.base
    (Scheme.toSpecΓ_naturality g.hom.base).symm (hp g)
    f.hom.base.appTop.hom f.hom.base (Scheme.toSpecΓ_naturality f.hom.base).symm (hp f)

/-- 定理D.8 の試験圏上の根スキームの関手。 -/
def roots : P.FullSubcategory ⥤ Scheme.{u} where
  obj Y := RootFamily.scheme Y.obj.base.toSpecΓ (p Y)
  map f := move p hp f
  map_id := move_id p hp
  map_comp f g := (move_comp p hp f g).symm

/-- 定理D.8 の各試験スキームへの射影。 -/
abbrev display (Y : P.FullSubcategory) := RootFamily.display Y.obj.base.toSpecΓ (p Y)

/-- 定理D.8 の任意の試験射に沿う根スキームの引き戻し。 -/
theorem roots_isPullback {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    IsPullback ((roots p hp).map f) (display p X) (display p Y) f.hom.base :=
  RootFamily.transition_isPullback _ _ (Scheme.toSpecΓ_naturality f.hom.base).symm (hp f)

end SHIGURE.Diagnostic.Tests
