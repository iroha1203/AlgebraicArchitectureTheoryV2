import Formal.SHIGURE.Part5.Transport.TensorConstraintChange
import Formal.SHIGURE.Part5.Transport.TensorClauseFunctor
import Formal.SHIGURE.Part5.Transport.TensorNamed

/-!
# 定理14.2　指定条件を含むテンソル図式の自然同型

## Implementation notes

元の構造で引き戻してから部分操作を拡大する経路と、変更後の原始宣言から
引き戻す経路を別々に定義する。定義域と値をグラフから回復し、両経路の射を
それぞれの関手の計算則で比較する。各対象に関する仮定は今回の環射だけに使う。
-/

open CategoryTheory
open scoped TensorProduct
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  {S T : Signature.{u}} {i : SemanticChanges.TensorTheory.Substitution k S T} (d : Translation i)

/-- 第一射影によりグラフから元の定義域を取り出す。 -/
theorem graph_domain {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (D : Submodule k M) (v : D →ₗ[k] N) :
    (valueGraph D v).map (LinearMap.fst k M N) = D := by
  rw [valueGraph, ← LinearMap.range_comp]
  exact Submodule.range_subtype D

/-- 同じ値グラフを持つ二つの部分操作は、同じ入力で同じ値になる。 -/
theorem graph_value {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {D E : Submodule k M} {v : D →ₗ[k] N} {w : E →ₗ[k] N} (h : valueGraph D v = valueGraph E w)
    (x : D) (y : E) (e : x.val = y.val) : v x = w y := by
  have hx : (x.val,v x) ∈ valueGraph D v := ⟨x,rfl⟩
  rw [h,e] at hx
  exact ((mem_graph E w _ _).mp hx).choose_spec.symm

section Object
variable (A : Diagrams k T) (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
  (hu : ∀ p, Function.Injective (project ((d.graph p).eval A)))
  (hm : ∀ p, Function.Injective ((d.domain A p).subtype.baseChange R))
  (hg : ∀ p, (d.graph p).Compatible R A)
  (hr : ∀ r, (d.rel r).Compatible R A)

include hr in
/-- 定理14.2 の対象の比較。変更後の値は変更先のグラフの唯一の出力として計算する。 -/
theorem Translation.square :
    extendTensorAt R (d.reduct A hu) hm =
      (d.change (algebraMap k R)).reduct (extendTensorAt R A h) (d.changed_unique R A h hu hm hg) := by
  let L := extendTensorAt R (d.reduct A hu) hm
  let B := extendTensorAt R A h
  let d' := d.change (algebraMap k R)
  let u := d.changed_unique R A h hu hm hg
  let D := d'.reduct B u
  have rel : L.rel = D.rel := by
    funext r
    exact (change_submodule R (A.carrier ∘ i.onSort) (S.relInputs r) ((d.rel r).eval A)).symm.trans
      ((d.rel r).eval_change R A h (hr r))
  have graph (p : S.Partial) :
      valueGraph (L.dom p) (L.partialValue p) = valueGraph (D.dom p) (D.partialValue p) :=
    (d.changed_graph R A h hu hm hg p).trans (d'.reduct_graph B u p).symm
  have dom : L.dom = D.dom := by
    funext p
    rw [← graph_domain (L.dom p) (L.partialValue p), graph p, graph_domain]
  refine domainData_ext (A := L) (B := D)
    (Functor.congr_obj (coefficient_square (R := R) i) A.toTensorStructure)
    (heq_of_eq rel) (heq_of_eq dom) ?_
  exact domainValues_heq (X := fun p : S.Partial => InputTensor R L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u))
    (v := L.partialValue) (w := D.partialValue) dom (fun p => graph_value (graph p))

end Object
/-- 同じ図式間の射は担体で同定できる。 -/
private theorem diagram_arrow_heq {A B D E : Diagrams R S} (ha : A = D) (hb : B = E)
    {f : A ⟶ B} {g : D ⟶ E} (h : HEq f.val g.val) : HEq f g := by
  subst D E
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

variable {C : Type v} [Category.{w} C] (F : C ⥤ Diagrams k T)
  (h : ∀ a p, Function.Injective (((F.obj a).dom p).subtype.baseChange R))
  (hu : ∀ a p, Function.Injective (project ((d.graph p).eval (F.obj a))))
  (hm : ∀ a p, Function.Injective ((d.domain (F.obj a) p).subtype.baseChange R))
  (hg : ∀ a p, (d.graph p).Compatible R (F.obj a))
  (hr : ∀ a r, (d.rel r).Compatible R (F.obj a))

include hr in
/-- 設定7.1 の交換に対応する二つの関手の同定。翻訳先の図式の全ての射を扱う。 -/
theorem Translation.functor_square :
    extendTensorDiagramAt R (d.pullback F hu) hm =
      (d.change (algebraMap k R)).pullback (extendTensorDiagramAt R F h)
        (fun a => d.changed_unique R (F.obj a) (h a) (hu a) (hm a) (hg a)) := by
  have obj (a : C) := d.square R (F.obj a) (h a) (hu a) (hm a) (hg a) (hr a)
  exact Functor.hext obj fun a b _ => diagram_arrow_heq R (obj a) (obj b) HEq.rfl

/-- 定理14.2。係数変更後の翻訳先から、指定部分操作の値と射を独立に再評価する自然同型。 -/
def Translation.interchange :
    extendTensorDiagramAt R (d.pullback F hu) hm ≅
      (d.change (algebraMap k R)).pullback (extendTensorDiagramAt R F h)
        (fun a => d.changed_unique R (F.obj a) (h a) (hu a) (hm a) (hg a)) :=
  eqToIso (d.functor_square R F h hu hm hg hr)

/-- 交換の各担体への作用は恒等写像となる。 -/
theorem Translation.interchange_onSort (a : C) (s : S.SortType) :
    (((d.interchange R F h hu hm hg hr).hom.app a).val s).hom =
      (LinearMap.id : R ⊗[k] (F.obj a).carrier (i.onSort s) →ₗ[R]
        R ⊗[k] (F.obj a).carrier (i.onSort s)) := by
  have transport {A B : Diagrams R S} (p : A = B) :
      (eqToHom p).val s = eqToHom (congrArg (fun X : Diagrams R S => X.carrier s) p) := by
    cases p
    rfl
  rw [interchange, eqToIso.hom, eqToHom_app, transport]
  rfl

end SHIGURE.Transport.TensorClause
