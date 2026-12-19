import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBounds

/-!
# 構成14.10b　生成辺と観測の係数切断

## Implementation notes

命題7.9の対称冪による係数層を用いる。担体に大域基底を要求すると
有限局所自由な図式の一部しか扱えないため、各操作の次数から係数切断を復元する。
係数切断を変更してから評価する式と、全テストの操作に基づく記録の輸送を比較する。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
open Carrier

variable {X Y T S : Scheme.{u}} {E F : Carrier X} {n : ℕ}

/-- 命題7.9の逆対応で、宣言した次数を満たす操作から全係数を取り出す。 -/
def coefficients (p : E ⟶ F) (h : degree p n) :
    (symmetricCoefficientSheaf E.obj F.obj n).val.obj (op ⊤) :=
  (symmetricCoefficientSheafNaturalEquiv E.obj F.obj E.finite F.finite n).symm ⟨p,h⟩

/-- 構成14.10b の係数変更と係数抽出の交換を、一つの原始操作について示す。 -/
theorem coefficients_pull (f : Y ⟶ X) (p : E ⟶ F) (h : degree p n) :
    coefficients ((pull f).map p) (bounded f n h) =
      symmetricCoefficientSectionPullback f E.obj F.obj E.finite F.finite n (coefficients p h) :=
  symmetricCoefficientSheafNaturalEquiv_pullback f E.obj F.obj E.finite F.finite n p h

/-- 命題7.9の復元式を変更先の任意のテストで読む。印の像への代入に用いる。 -/
theorem coefficients_pull_apply (f : Y ⟶ X) (p : E ⟶ F) (h : degree p n)
    (g : S ⟶ Y) (y : ModulePoint ((pull f).obj E).obj g) :
    symmetricCoefficientSectionApp ((pull f).obj E).obj ((pull f).obj F).obj
      ((pull f).obj E).finite ((pull f).obj F).finite n
      (symmetricCoefficientSectionPullback f E.obj F.obj E.finite F.finite n (coefficients p h))
      S g y = (points g).map ((pull f).map p) y := by
  rw [← coefficients_pull]
  exact symmetricCoefficientSheafNaturalEquiv_recover_app _ _ ((pull f).obj E).finite
    ((pull f).obj F).finite n ((pull f).map p) (bounded f n h) S g y

variable {V : Type v} [Quiver.{v} V] {O : Paths V ⥤ Carrier X} {d : Bounds V} {A : State O}

/-- 構成14.10b の各生成辺で、変更した図式から元の係数切断の像を回復する。 -/
theorem Within.edge_coefficients (h : Within d A) (f : Y ⟶ X) {a b : V} (e : a ⟶ b) :
    coefficients (((Change.states (pull f) O).obj A).left.map ((Paths.of V).map e))
      ((h.change f).edge e) =
      symmetricCoefficientSectionPullback f _ _ (A.left.obj ((Paths.of V).obj a)).finite
        (A.left.obj ((Paths.of V).obj b)).finite (d.edge e)
        (coefficients (A.left.map ((Paths.of V).map e)) (h.edge e)) :=
  coefficients_pull f (A.left.map ((Paths.of V).map e)) (h.edge e)

/-- 構成14.10b の各原始観測で、値対象にも同じ係数変更を施す。 -/
theorem Within.obs_coefficients (h : Within d A) (f : Y ⟶ X) (a : Paths V) :
    coefficients (((Change.states (pull f) O).obj A).obs a) ((h.change f).obs a) =
      symmetricCoefficientSectionPullback f _ _ (A.left.obj a).finite (O.obj a).finite (d.obs a)
        (coefficients (A.obs a) (h.obs a)) :=
  coefficients_pull f (A.obs a) (h.obs a)

/-- 構成14.10b の生記録の評価。変更した観測係数に、輸送した印を状態写像で
送った点を代入すると、全テストで変更先の評価値が得られる。 -/
theorem Within.value_coefficients {q : T ⟶ X} {g : S ⟶ Y} {x : Step O (points q)}
    (h : Within d x.dst) (f : Y ⟶ X) (t : Over.mk (g ≫ f) ⟶ Over.mk q) (a : Paths V) :
    symmetricCoefficientSectionApp ((pull f).obj (x.dst.left.obj a)).obj
      ((pull f).obj (O.obj a)).obj ((pull f).obj (x.dst.left.obj a)).finite
      ((pull f).obj (O.obj a)).finite (d.obs a)
      (symmetricCoefficientSectionPullback f _ _ (x.dst.left.obj a).finite (O.obj a).finite
        (d.obs a) (coefficients (x.dst.obs a) (h.obs a)))
      S g ((points g).map ((pull f).map (x.h a)) ((mark f t).app _ (x.mark a))) =
        (Change.send (pull f) (mark f t) x).value a :=
  coefficients_pull_apply f (x.dst.obs a) (h.obs a) g _

end SHIGURE.Transport.Execution.Marked.Poly
