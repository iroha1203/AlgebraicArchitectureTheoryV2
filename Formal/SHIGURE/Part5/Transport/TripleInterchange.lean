import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-!
# 定理14.2　係数変更と理論引き戻しの三段階の整合

## Implementation notes

第7章の実現方式に付随する比較の合成を、対象上の射の等式として記す。
二段階の合成則の間には、内側の合成比較に関する外側の交換同型の自然性が
必要である。係数側では共変、理論側では反変のため、射の順を分けて示す。
-/

universe b j bh jh ch c
open CategoryTheory
namespace SHIGURE.Transport
open SemanticChanges

variable {B : Type b} {J : Type j} [Category.{bh} B] [Category.{jh} J]
  (F : CoefficientTheoryFamily.{b,j,bh,jh,ch,c} B J)

/-- 係数を三回拡大してから交換する道と、各拡大のたびに交換する道の比較。 -/
theorem coefficient_triple {R S E L : B} (f : R ⟶ S) (g : S ⟶ E) (h : E ⟶ L)
    {P Q : J} (u : P ⟶ Q) (A : F.fiber R Q) :
    (F.coefficientChange h P).map
        ((F.coefficientComposition f g P).hom.app ((F.theoryPullback R u).obj A)) ≫
      (F.coefficientComposition (f ≫ g) h P).hom.app ((F.theoryPullback R u).obj A) ≫
      (F.interchange ((f ≫ g) ≫ h) u).hom.app A =
    (F.coefficientChange h P).map
        ((F.coefficientChange g P).map ((F.interchange f u).hom.app A)) ≫
      (F.coefficientChange h P).map
        ((F.interchange g u).hom.app ((F.coefficientChange f Q).obj A)) ≫
      (F.interchange h u).hom.app
        ((F.coefficientChange g Q).obj ((F.coefficientChange f Q).obj A)) ≫
      (F.theoryPullback L u).map
        ((F.coefficientChange h Q).map ((F.coefficientComposition f g Q).hom.app A) ≫
          (F.coefficientComposition (f ≫ g) h Q).hom.app A) := by
  have n := F.interchange_naturality h u ((F.coefficientComposition f g Q).hom.app A)
  simp only [Functor.comp_map, Functor.comp_obj] at n
  rw [F.interchange_coefficientComposition, ← Category.assoc, ← Functor.map_comp,
    F.interchange_coefficientComposition]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((F.coefficientChange h P).map
    ((F.theoryPullback E u).map ((F.coefficientComposition f g Q).hom.app A))), n,
    Category.assoc (obj := F.fiber L P)]

/-- 三つの解釈で引き戻す場合は外側の理論から順に係数変更を交換する。 -/
theorem theory_triple {R S : B} (f : R ⟶ S) {P Q W Z : J}
    (u : P ⟶ Q) (v : Q ⟶ W) (w : W ⟶ Z) (A : F.fiber R Z) :
    (F.coefficientChange f P).map
        ((F.theoryPullback R u).map ((F.theoryComposition R v w).hom.app A)) ≫
      (F.coefficientChange f P).map ((F.theoryComposition R u (v ≫ w)).hom.app A) ≫
      (F.interchange f (u ≫ v ≫ w)).hom.app A =
    (F.interchange f u).hom.app
        ((F.theoryPullback R v).obj ((F.theoryPullback R w).obj A)) ≫
      (F.theoryPullback S u).map
        ((F.interchange f v).hom.app ((F.theoryPullback R w).obj A)) ≫
      (F.theoryPullback S u).map ((F.theoryPullback S v).map ((F.interchange f w).hom.app A)) ≫
      (F.theoryPullback S u).map
        ((F.theoryComposition S v w).hom.app ((F.coefficientChange f Z).obj A)) ≫
      (F.theoryComposition S u (v ≫ w)).hom.app ((F.coefficientChange f Z).obj A) := by
  have n := F.interchange_naturality f u ((F.theoryComposition R v w).hom.app A)
  simp only [Functor.comp_map, Functor.comp_obj] at n
  rw [F.interchange_theoryComposition, ← Category.assoc (obj := F.fiber S P), n, Category.assoc (obj := F.fiber S P),
    ← Category.assoc ((F.theoryPullback S u).map
      ((F.coefficientChange f Q).map ((F.theoryComposition R v w).hom.app A))),
    ← Functor.map_comp, F.interchange_theoryComposition]
  simp only [Functor.map_comp, Category.assoc]

end SHIGURE.Transport
