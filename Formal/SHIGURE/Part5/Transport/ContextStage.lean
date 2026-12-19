import Formal.SHIGURE.Part5.Transport.SolutionFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-!
# 定理14.10　解の比較と記録への射影

## Implementation notes

底の違う四つの解族を扱うため、一つの端点と評価式をまとめて添字にする。
構成8.8 の比較射は元の記録の射によって一意に決まる。射影の忠実性を
単位と合成に用い、その充満性は仮定しない。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges
universe u v i k w u' v' i' k' w' u'' v'' i'' k'' w''
noncomputable section
namespace SHIGURE.Transport.Solution

/-- 一つの文脈・係数で端点を固定した評価条件の入力。 -/
structure Stage where
  /-- 許容記録。 -/
  C : Type u
  /-- 全ての比較射。 -/
  [records : Groupoid.{v} C]
  /-- 端点の圏。 -/
  M : Type i
  /-- 端点間の射。 -/
  [models : Category.{k} M]
  /-- 取り出す端点。 -/
  P : C ⥤ M
  /-- 固定する対象。 -/
  a : M
  /-- 出力の型。 -/
  E : Type w
  /-- 同定付き記録で評価する式。 -/
  t : Formula (EndpointFiber P a) E
  /-- 評価条件。 -/
  V : Set E

attribute [instance] Stage.records Stage.models

namespace Stage
variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w'}}

/-- 構成8.8 の引き戻しそのもの。 -/
abbrev Sol (X : Stage) := Fiber X.t X.V

/-- 二つの射影の合成で許容記録に戻る。 -/
def forget (X : Stage) : X.Sol ⥤ X.C :=
  CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₁ _ _

/-- 比較射の同一性は許容記録上で検出できる。 -/
theorem hom_ext {x y : X.Sol} {f g : x ⟶ y} (h : f.fst.fst = g.fst.fst) : f = g :=
  CategoricalPullback.hom_ext (CategoricalPullback.hom_ext h (Subsingleton.elim _ _))
    (Subsingleton.elim _ _)

/-- 端点同定の条件を保つ記録の比較から解の比較への一意な持ち上げ。 -/
def lift {x y : X.Sol} (f : x.fst.fst ⟶ y.fst.fst)
    (h : X.P.map f ≫ y.fst.iso.hom = x.fst.iso.hom) : x ⟶ y :=
  evaluatedHomEquiv _ _ x y (endpointFiberHom _ _ f h)

/-- 持ち上げた比較の記録成分。 -/
theorem lift_fst {x y : X.Sol} (f : x.fst.fst ⟶ y.fst.fst)
    (h : X.P.map f ≫ y.fst.iso.hom = x.fst.iso.hom) : (lift f h).fst.fst = f := rfl

variable {H G : X.Sol ⥤ Y.Sol} (r : H ⋙ Y.forget ≅ G ⋙ Y.forget)
    (comm : ∀ x, Y.P.map (r.hom.app x) ≫ (G.obj x).fst.iso.hom = (H.obj x).fst.iso.hom)

/-- 記録の自然同型が端点の同定と整合するとき、解の比較に持ち上げる。 -/
def liftIso : H ≅ G :=
  NatIso.ofComponents (fun x => asIso (lift (x := H.obj x) (y := G.obj x)
    (r.hom.app x) (comm x))) (fun f => hom_ext (r.hom.naturality f))

/-- 比較の記録への射影は最初の自然同型。 -/
theorem liftIso_fst (x : X.Sol) :
    ((liftIso r comm).hom.app x).fst.fst = r.hom.app x := rfl

end Stage
end SHIGURE.Transport.Solution
