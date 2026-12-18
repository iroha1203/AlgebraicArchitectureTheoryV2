import Formal.SHIGURE.Part5.Transport.TensorConstraint

/-!
# 定理14.2　翻訳したグラフから部分操作を復元する

## Implementation notes

第一射影がグラフ上で単射ならば射影像から証人への逆写像が定まる。
第二射影で値を読むと、同じグラフを持つ線形写像を一意に復元できる。
定義域を入力テンソル全体へ拡張する操作は行わない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k M N : Type u} [CommRing k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- グラフから入力への射影。 -/
def project (G : Submodule k (M × N)) : G →ₗ[k] M :=
  (LinearMap.fst k M N).comp G.subtype

/-- 部分操作の値グラフへの所属。 -/
theorem mem_graph (D : Submodule k M) (v : D →ₗ[k] N) (x : M) (y : N) :
    (x,y) ∈ valueGraph D v ↔ ∃ hx : x ∈ D, v ⟨x,hx⟩ = y := by
  constructor
  · rintro ⟨⟨z,hz⟩, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (z,v ⟨z,hz⟩) = (x,y) from he)
    exact ⟨hz,rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

/-- 値グラフの第一射影は単射である。 -/
theorem project_injective (D : Submodule k M) (v : D →ₗ[k] N) :
    Function.Injective (project (valueGraph D v)) := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ (e : x = x')
  subst x'
  obtain ⟨_,rfl⟩ := (mem_graph D v x y).mp h
  obtain ⟨_,rfl⟩ := (mem_graph D v x y').mp h'
  rfl

/-- 入力への射影をその像に制限した同型。 -/
def projectEquiv (G : Submodule k (M × N)) (h : Function.Injective (project G)) :
    G ≃ₗ[k] G.map (LinearMap.fst k M N) :=
  (LinearEquiv.ofInjective (project G) h).trans (LinearEquiv.ofEq _ _
    (by rw [project, LinearMap.range_comp, Submodule.range_subtype]))

/-- 翻訳したグラフの各入力に対応する一意な出力。 -/
def decode (G : Submodule k (M × N)) (h : Function.Injective (project G)) :
    G.map (LinearMap.fst k M N) →ₗ[k] N :=
  (LinearMap.snd k M N).comp (G.subtype.comp (projectEquiv G h).symm.toLinearMap)

/-- 復元した部分操作は指定されたグラフに一致する。 -/
theorem graph_decode (G : Submodule k (M × N)) (h : Function.Injective (project G)) :
    valueGraph _ (decode G h) = G := by
  let e := projectEquiv G h
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    have he : (e.symm z).val.1 = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    have eq : (z.val, decode G h z) = (e.symm z).val := Prod.ext he.symm rfl
    change (z.val, decode G h z) ∈ G
    rw [eq]
    exact (e.symm z).property
  · intro x hx
    let z : G := ⟨x,hx⟩
    refine ⟨e z, Prod.ext rfl ?_⟩
    exact congrArg (fun t : G => t.val.2) (e.symm_apply_apply z)

variable {S T : Signature.{u}} {i : SemanticChanges.TensorTheory.Substitution k S T}
  (d : Translation i) (A : Diagrams k T)
  (h : ∀ p, Function.Injective (project ((d.graph p).eval A)))

/-- 対象上の引き戻し。部分操作については翻訳されたグラフの機能性だけを使う。 -/
def Translation.reduct : Diagrams k S where
  toTensorStructure := structurePullback i A.toTensorStructure
  rel r := (d.rel r).eval A
  dom p := d.domain A p
  partialValue p := decode _ (h p)

/-- 引き戻した図式の値グラフは翻訳先で評価した式の解である。 -/
theorem Translation.reduct_graph (p : S.Partial) :
    valueGraph ((d.reduct A h).dom p) ((d.reduct A h).partialValue p) = (d.graph p).eval A :=
  graph_decode _ (h p)

end SHIGURE.Transport.TensorClause
