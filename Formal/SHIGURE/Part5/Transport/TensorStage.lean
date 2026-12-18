import Formal.SHIGURE.Part5.Transport.TensorClauseSquare
import Formal.SHIGURE.Part5.Transport.TensorCoherenceTower

/-!
# 定理14.2　各段の係数変更で使う条件

## Implementation notes

同じ入力に複数の環射を施すとき、検査は各段に実際に現れるものだけでよい。
原始の部分操作と翻訳された部分操作の包含を区別する。関係は像だけで指定できる。
中間の図式での包含の単射性は二段目までの係数変更の条件から導く。
-/

open CategoryTheory
open scoped TensorProduct
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  {P Q : Signature.{u}} {i : SemanticChanges.TensorTheory.Substitution k P Q}

/-- 一つの環射に関する包含・交差・核の検査。 -/
structure Stage (d : Translation i) (A : Diagrams k Q)
    (R : Type u) [CommRing R] [Algebra k R] : Prop where
  /-- 翻訳先の各原始部分操作の定義域。 -/
  source : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)
  /-- 翻訳式により指定された定義域。 -/
  target : ∀ p, Function.Injective ((d.domain A p).subtype.baseChange R)
  /-- 部分操作のグラフに現れる交差と核。 -/
  graph : ∀ p, (d.graph p).Compatible R A
  /-- 関係の式に現れる交差と核。 -/
  relation : ∀ r, (d.rel r).Compatible R A

namespace Stage

variable [Algebra k R] {d : Translation i} {A : Diagrams k Q}

/-- 平坦性は十分条件である。 -/
theorem of_flat [Module.Flat k R] (d : Translation i) (A : Diagrams k Q) : Stage d A R where
  source p := Module.Flat.lTensor_preserves_injective_linearMap (M := R) _ (A.dom p).subtype_injective
  target p := Module.Flat.lTensor_preserves_injective_linearMap (M := R) _ (d.domain A p).subtype_injective
  graph p := (d.graph p).compatible_of_flat R A
  relation r := (d.rel r).compatible_of_flat R A

variable (c : Stage d A R) (u : ∀ p, Function.Injective (project ((d.graph p).eval A)))

/-- 変更後の翻訳先の図式。 -/
abbrev model : Diagrams R Q := extendTensorAt R A c.source

include u in
/-- 変更後に翻訳を再評価するための機能性。 -/
theorem unique : ∀ p, Function.Injective
    (project (((d.change (algebraMap k R)).graph p).eval c.model)) :=
  d.changed_unique R A c.source u c.target c.graph

/-- 各段の交換射。 -/
def comparison :
    (show Diagrams R P from extendTensorAt R (d.reduct A u) c.target) ≅
      (d.change (algebraMap k R)).reduct c.model (c.unique u) :=
  eqToIso (d.square R A c.source u c.target c.graph c.relation)

/-- 一つの図式を取り出した自然同型の成分と一致する。 -/
theorem comparison_app {C : Type v} [Category.{w} C] (F : C ⥤ Diagrams k Q)
    (g : ∀ X, Stage d (F.obj X) R)
    (v : ∀ X p, Function.Injective (project ((d.graph p).eval (F.obj X)))) (X : C) :
    (d.interchange R F (fun Y => (g Y).source) v (fun Y => (g Y).target)
      (fun Y => (g Y).graph) (fun Y => (g Y).relation)).app X = (g X).comparison (v X) := by
  apply Iso.ext
  exact eqToHom_app _ _

/-- 交換射は担体上で恒等写像。 -/
theorem comparison_onSort (s : P.SortType) :
    ((c.comparison u).hom.val s).hom =
      (LinearMap.id : R ⊗[k] A.carrier (i.onSort s) →ₗ[R] R ⊗[k] A.carrier (i.onSort s)) := by
  rw [comparison, eqToIso.hom, tensor_transport_sort]
  rfl

variable [Algebra k S] [Algebra R S] [IsScalarTower k R S] (g : Stage d A S)

include u g

/-- 合成係数での条件から中間の像の包含の単射性が従う。 -/
theorem next_target (p : P.Partial) : Function.Injective
    (((d.change (algebraMap k R)).domain c.model p).subtype.baseChange S) := by
  have e : (show Diagrams R P from extendTensorAt R (d.reduct A u) c.target) =
      (d.change (algebraMap k R)).reduct c.model (c.unique u) :=
    d.square R A c.source u c.target c.graph c.relation
  have t := tensor_tower_injective (d.reduct A u) c.target g.target p
  exact (congrArg (fun D : Diagrams R P => Function.Injective ((D.dom p).subtype.baseChange S)) e).mp t

/-- 二段目の係数変更には新たに現れる交差と核の条件だけを追加する。 -/
theorem next (hg : ∀ p, ((d.change (algebraMap k R)).graph p).Compatible S c.model)
    (hr : ∀ r, ((d.change (algebraMap k R)).rel r).Compatible S c.model) :
    Stage (d.change (algebraMap k R)) c.model S :=
  ⟨tensor_tower_injective A c.source g.source, c.next_target u g, hg, hr⟩

end Stage
end SHIGURE.Transport.TensorClause
