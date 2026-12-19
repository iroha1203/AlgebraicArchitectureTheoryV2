import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialMeaning
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModelMap
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialKeep
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBase

/-!
# 構成14.10b　意味射の両端と線形な比較の交換

## Implementation notes

意味圏で構成した線形な射の等号を観測付き図式の頂点で確認する。
主成分の比較の制限と係数変更の式をそれぞれの端に適用する。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

variable (j : L ⥤q V) (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q)
    (d : Bounds V) (O : Paths V ⥤ Carrier X)

/-- 辺の忘却では残る各端の線形同型は恒等。 -/
def endpoints (P : Carrier X ⥤ Type u) :
    (reading j d O P).admitted ⋙ meaning (d.keep j) (paths j ⋙ O) P ≅
      meaning d O P ⋙ mapChanges (selectModel j d O) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y a
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply Core.hom_ext
    apply Arrow.hom_ext <;> apply Model.hom_ext <;> apply Over.OverMorphism.ext <;>
      apply NatTrans.ext <;> funext i
    · exact congrArg (fun t : (keepPart j d O P).obj x.obj.main ⟶
        (keepPart j d O P).obj y.obj.main => t.val.left.hom.app i) (main_keep j d O P a)
    · exact congrArg (fun t : (keepPart j d O P).obj x.obj.main ⟶
        (keepPart j d O P).obj y.obj.main => t.val.right.hom.app i) (main_keep j d O P a))

/-- 比較の両端を係数変更したときの可換式。 -/
theorem base_naturality {x y : Admitted d O P} (a : x ⟶ y) :
    (meaning d (O ⋙ pull f) Q).map ((baseReading f η d O).admitted.map a) =
      (mapChanges (pullModel f d O)).map ((meaning d O P).map a) := by
    apply Core.hom_ext
    apply Arrow.hom_ext <;> apply Model.hom_ext <;> apply Over.OverMorphism.ext <;>
      apply NatTrans.ext <;> funext i
    · exact congrArg (fun t : (changePart f η d O).obj x.obj.main ⟶
        (changePart f η d O).obj y.obj.main => t.val.left.hom.app i) (main_base f η d O a)
    · exact congrArg (fun t : (changePart f η d O).obj x.obj.main ⟶
        (changePart f η d O).obj y.obj.main => t.val.right.hom.app i) (main_base f η d O a)

/-- 係数変更による両端と状態射の同定。 -/
def baseId (x : Admitted d O P) :
    (meaning d (O ⋙ pull f) Q).obj ((baseReading f η d O).admitted.obj x) ≅
      (mapChanges (pullModel f d O)).obj ((meaning d O P).obj x) :=
  Iso.refl _

/-- 係数変更の恒等同定は線形な比較に自然。 -/
theorem baseId_natural {x y : Admitted d O P} (a : x ⟶ y) :
    (meaning d (O ⋙ pull f) Q).map ((baseReading f η d O).admitted.map a) ≫
      (baseId f η d O y).hom =
    (baseId f η d O x).hom ≫ (mapChanges (pullModel f d O)).map ((meaning d O P).map a) := by
  simp only [baseId, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact base_naturality f η d O a

/-- 係数変更後の意味射は各端の加群層を引き戻したもの。 -/
def baseEndpoints :
    (baseReading f η d O).admitted ⋙ meaning d (O ⋙ pull f) Q ≅
      meaning d O P ⋙ mapChanges (pullModel f d O) :=
  NatIso.ofComponents (baseId f η d O) (fun a => baseId_natural f η d O a)

end SHIGURE.Transport.Execution.Marked.Poly
