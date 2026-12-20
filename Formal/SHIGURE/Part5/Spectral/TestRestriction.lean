import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part5.Geometry.EtaleContinuous
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-!
# 定理D.8・16.32　試験スキームと étale 制限

## Implementation notes

第6章の擬関手の Grothendieck 構成で、試験対象の条件を満たす充満部分圏を取る。
滑らかな試験射の間の射をすべて étale に限定すると任意の試験射の比較を
表せないので、étale という条件は被覆に使う標準的な持ち上げにだけ課す。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory) (U : Y.obj.base.Etale)

/-- 定理D.8 の試験対象の制限。滑らかな試験が étale 前合成で閉じる条件を使う。 -/
def restrict : P.FullSubcategory :=
  ⟨CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom, stable Y U⟩

/-- 定理D.8 の試験対象への標準的な射。第6章の擬関手による引き戻しを用いる。 -/
def arrow : restrict stable Y U ⟶ Y :=
  ObjectProperty.homMk (CoGrothendieck.cartesianLift Y.obj.fiber (overBase U).hom)

/-- 定理D.8 の試験射の基底は指定した étale 近傍の射である。 -/
theorem arrow_base : (arrow stable Y U).hom.base = (overBase U).hom := rfl

variable {Y} {U} {Z : P.FullSubcategory} (p : Z ⟶ Y) (g : Z.obj.base ⟶ (overBase U).left)
  (e : p.hom.base = g ≫ (overBase U).hom)

/-- 定理D.8 の被覆の基底変更に使う因数分解。基底での可換性だけを要求する。 -/
def factor (w : p.hom.base = g ≫ (overBase U).hom) : Z ⟶ restrict stable Y U := by
  letI := CoGrothendieck.isStronglyCartesian_homCartesianLift Y.obj.fiber (overBase U).hom
  letI : Functor.IsHomLift (CoGrothendieck.forget G) p.hom.base p.hom := .map p.hom
  exact ObjectProperty.homMk (Functor.IsStronglyCartesian.map (CoGrothendieck.forget G)
    (overBase U).hom (CoGrothendieck.cartesianLift Y.obj.fiber (overBase U).hom) w p.hom)

/-- 定理D.8 の因数分解は指定した基底射を持つ。 -/
theorem factor_base : (factor stable p g e).hom.base = g := by
  letI := CoGrothendieck.isStronglyCartesian_homCartesianLift Y.obj.fiber (overBase U).hom
  letI : Functor.IsHomLift (CoGrothendieck.forget G) p.hom.base p.hom := .map p.hom
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using IsHomLift.fac' (CoGrothendieck.forget G) g
    (Functor.IsStronglyCartesian.map (CoGrothendieck.forget G)
      (overBase U).hom (CoGrothendieck.cartesianLift Y.obj.fiber (overBase U).hom) e p.hom)

/-- 定理D.8 の因数分解の合成は元の試験射に戻る。 -/
theorem factor_arrow : factor stable p g e ≫ arrow stable Y U = p := by
  letI := CoGrothendieck.isStronglyCartesian_homCartesianLift Y.obj.fiber (overBase U).hom
  letI : Functor.IsHomLift (CoGrothendieck.forget G) p.hom.base p.hom := .map p.hom
  apply ObjectProperty.hom_ext
  exact Functor.IsStronglyCartesian.fac (CoGrothendieck.forget G)
    (overBase U).hom (CoGrothendieck.cartesianLift Y.obj.fiber (overBase U).hom) e p.hom

end SHIGURE.Diagnostic.Tests
