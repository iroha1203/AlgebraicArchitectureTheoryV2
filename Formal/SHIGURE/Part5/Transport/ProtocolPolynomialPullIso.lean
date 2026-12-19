import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBounds

/-!
# 構成14.10b　多項式方式の係数変更の標準比較

## Implementation notes

命題7.9 の加群層の標準同型を線形な操作に移す。自然性は線形写像に限らず
全てのテストで指定された操作について証明する。こうして原始観測や合成経路にも
同じ比較を使い、状態の比較に必要な両方向の線形性は別途取り出せる。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations
universe u
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly.Carrier
variable {X Y Z : Scheme.{u}}

/-- 構成14.10b の状態の同型を、加群層の同型から全テスト上に誘導する。 -/
def linearIso {A B : Carrier X} (e : A.obj ≅ B.obj) : A ≅ B where
  hom := linear e.hom
  inv := linear e.inv
  hom_inv_id := (SheafNaturalMap.ofModuleHom_comp e.hom e.inv).symm.trans
    ((congrArg SheafNaturalMap.ofModuleHom e.hom_inv_id).trans (SheafNaturalMap.ofModuleHom_id _))
  inv_hom_id := (SheafNaturalMap.ofModuleHom_comp e.inv e.hom).symm.trans
    ((congrArg SheafNaturalMap.ofModuleHom e.inv_hom_id).trans (SheafNaturalMap.ofModuleHom_id _))

/-- 命題7.9 の恒等係数変更の成分を、構成14.10b の全操作に自然な形にまとめる。 -/
def pullId (X : Scheme.{u}) : pull (𝟙 X) ≅ 𝟭 (Carrier X) :=
  NatIso.ofComponents (fun A => linearIso ((Scheme.Modules.pullbackId X).app A.obj))
    (fun {A B} h => by
      apply hom_ext
      intro T q x
      exact SheafNaturalMap.pullback_id_app (E := A.obj) (F := B.obj) h T q x)

/-- 命題7.9 の二段の係数変更と一度の係数変更の間の自然同型。 -/
def pullComp (f : Y ⟶ X) (k : Z ⟶ Y) : pull f ⋙ pull k ≅ pull (k ≫ f) :=
  NatIso.ofComponents (fun A => linearIso ((Scheme.Modules.pullbackComp k f).app A.obj))
    (fun {A B} h => by
      apply hom_ext
      intro T q x
      exact SheafNaturalMap.pullback_comp_app (E := A.obj) (F := B.obj) f k h T q x)

/-- 恒等係数変更の状態比較とその逆に使う加群層の射を特定する。 -/
theorem pullId_linear (A : Carrier X) :
    linearMaps X ((pullId X).hom.app A) ∧ linearMaps X ((pullId X).inv.app A) :=
  ⟨⟨(Scheme.Modules.pullbackId X).hom.app A.obj,rfl⟩,
    ⟨(Scheme.Modules.pullbackId X).inv.app A.obj,rfl⟩⟩

/-- 合成の状態比較も逆比較も元の加群層の同型の線形な作用である。 -/
theorem pullComp_linear (f : Y ⟶ X) (k : Z ⟶ Y) (A : Carrier X) :
    linearMaps Z ((pullComp f k).hom.app A) ∧ linearMaps Z ((pullComp f k).inv.app A) :=
  ⟨⟨(Scheme.Modules.pullbackComp k f).hom.app A.obj,rfl⟩,
    ⟨(Scheme.Modules.pullbackComp k f).inv.app A.obj,rfl⟩⟩

/-- 恒等比較をテストで評価し、印の輸送に使う射を得る。 -/
theorem pullId_apply {T : Scheme.{u}} (q : T ⟶ X) (A : Carrier X)
    (x : (points q).obj ((pull (𝟙 X)).obj A)) :
    (points q).map ((pullId X).hom.app A) x =
      x ≫ (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackId X).hom.app A.obj) := rfl

/-- 合成比較をテストで評価し、二段の印を読み直す射を得る。 -/
theorem pullComp_apply (f : Y ⟶ X) (k : Z ⟶ Y) {T : Scheme.{u}} (r : T ⟶ Z)
    (A : Carrier X) (x : (points r).obj ((pull k).obj ((pull f).obj A))) :
    (points r).map ((pullComp f k).hom.app A) x =
      x ≫ (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp k f).hom.app A.obj) := rfl

end SHIGURE.Transport.Execution.Marked.Poly.Carrier
