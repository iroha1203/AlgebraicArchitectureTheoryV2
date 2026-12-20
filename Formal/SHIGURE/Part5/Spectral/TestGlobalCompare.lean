import Formal.SHIGURE.Part5.Spectral.TestGlobal
import Formal.SHIGURE.Part5.Spectral.TestCompare

/-!
# 定理D.8・16.32　試験圏の層の制限と補題D.6 の基底変更射

## Implementation notes

試験圏の層の切断を `changeArrow` に沿って制限し、小 étale site の随伴で逆像側へ移す。
面に沿う制限を含む層射と可換になるよう、任意の層に対する自然変換として構成する。
根の層では各近傍の局所定数関数を比較する。茎の同型だけからは、試験圏での切断の
制限が補題D.6 の指定する比較射を与えることは直接には分からない。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

attribute [local instance] hasSheafifyModule

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Λ : Type u) [Ring Λ] {X Y : P.FullSubcategory} (f : X ⟶ Y)

/-- 定理D.8 の試験射に沿う切断の制限。試験対象の étale 制限に対する閉性
`stable` は商の滑らかな試験では `smooth_restrict` から得る。 -/
def evaluationChangeAdj :
    evaluation stable Y Λ ⟶ evaluation stable X Λ ⋙ forward f.hom.base Λ where
  app F := ⟨{
    app := fun U => F.val.map (changeArrow stable f U.unop).op
    naturality := by
      intro U V d
      change F.val.map (along stable Y d.unop).op ≫ F.val.map (changeArrow stable f V.unop).op =
        F.val.map (changeArrow stable f U.unop).op ≫
          F.val.map (along stable X ((change f.hom.base).map d.unop)).op
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
        changeArrow_naturality] }⟩
  naturality F H a := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (a.val.naturality (changeArrow stable f U.unop).op).symm

/-- 定理D.8 の `evaluationChangeAdj` の切断での表示。任意の試験射について
`changeArrow` が étale 近傍の第一射影を持ち上げる。 -/
theorem evaluationChangeAdj_app (F : Sheaf (topology stable) (ModuleCat.{u+1} Λ))
    (U : Y.obj.base.Etale) :
    ((evaluationChangeAdj stable Λ f).app F).val.app (op U) =
      F.val.map (changeArrow stable f U).op := rfl

/-- 定理D.8 の試験射に沿う逆像からの射。補題D.6 の任意の診断係数環について、
`inverseAdj` により切断の制限を移す。 -/
def evaluationChange :
    evaluation stable Y Λ ⋙ backward f.hom.base Λ ⟶ evaluation stable X Λ where
  app F := ((inverseAdj f.hom.base Λ).homEquiv _ _).symm ((evaluationChangeAdj stable Λ f).app F)
  naturality F H a := (inverseAdj f.hom.base Λ).homEquiv_naturality_right_square
    ((evaluation stable Y Λ).map a) ((evaluationChangeAdj stable Λ f).app H)
    ((evaluationChangeAdj stable Λ f).app F) ((evaluation stable X Λ).map a)
    ((evaluationChangeAdj stable Λ f).naturality a)

/-- 定理D.8 の `evaluationChange` を順像側で計算する API。任意の試験射に対し
小 étale site の随伴を使う。 -/
theorem homEquiv_evaluationChange (F : Sheaf (topology stable) (ModuleCat.{u+1} Λ)) :
    (inverseAdj f.hom.base Λ).homEquiv _ _ ((evaluationChange stable Λ f).app F) =
      (evaluationChangeAdj stable Λ f).app F :=
  Equiv.apply_symm_apply _ _

/-- 定理D.8 の順像側での比較。構成D.7 の多項式の基底変更則 `hp` により
試験圏の切断の制限は、各試験で `globalIso` を通じて補題D.6 の切断の写像になる。 -/
theorem globalIso_compareAdj :
    (evaluationChangeAdj stable Λ f).app (global p hp stable Λ) ≫
        (forward f.hom.base Λ).map (globalIso p hp stable Λ X).hom =
      (globalIso p hp stable Λ Y).hom ≫ compareAdj (roots_isPullback p hp f) Λ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant ((roots p hp).obj (restrict stable Y U.unop)) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : above (display p X) ((change f.hom.base).obj U.unop) ⟶
    (roots p hp).obj (restrict stable Y U.unop) => t (k z))
    (aboveIso_inv_changeArrow p hp stable f U.unop)

/-- 定理D.8・16.32 の逆像側での比較。構成D.7 の係数の自然性と試験の étale
制限への閉性の下、任意の試験射に沿う制限は補題D.6 の標準比較射に一致する。 -/
theorem globalIso_compare :
    (evaluationChange stable Λ f).app (global p hp stable Λ) ≫ (globalIso p hp stable Λ X).hom =
      (backward f.hom.base Λ).map (globalIso p hp stable Λ Y).hom ≫
        compare (roots_isPullback p hp f) Λ :=
  ((inverseAdj f.hom.base Λ).homEquiv_naturality_right_square
    (globalIso p hp stable Λ Y).hom (compareAdj (roots_isPullback p hp f) Λ)
    ((evaluationChangeAdj stable Λ f).app (global p hp stable Λ)) (globalIso p hp stable Λ X).hom
    (globalIso_compareAdj p hp stable Λ f).symm).symm

end SHIGURE.Diagnostic.Tests
