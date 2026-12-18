import Formal.SHIGURE.Part5.Transport.TreeFree

/-!
# 構成14.6b　木の評価と自由多重線形構造の普遍性

## Implementation notes

生成元に指定した像を葉に置き、各節を目標構造の操作で評価する。
木全体は無限集合にもなるため、全ての木にわたる和を取る代わりに
`Basis.constr` で各木の値を自由加群に線形に延長する。
操作の入力位置は有限なので、操作保存は `Basis.ext_multilinear` により
木の組で検査できる。入力のない操作も空の組で扱える。
-/

open CategoryTheory Module
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Tree

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {G : σ.SortType → Type u}
variable (A : TensorStructure R σ) (v : ∀ s, G s → A.carrier s)

/-- 構成14.6b の葉への割当てから、各木の値を目標構造で再帰的に計算する。 -/
private def value (s : σ.SortType) (t : Tree σ G s) : A.carrier s :=
  Tree.rec (motive := fun s _ => A.carrier s)
    (fun {s} x => v s x)
    (fun f _ ih => A.total f ih)
    (fun q _ ih => A.quantity q ih) t

/-- 木の評価を各 sort の自由加群からの線形写像に延長する。 -/
private def evalLinear (s : σ.SortType) : space R σ G s →ₗ[R] A.carrier s :=
  (basis R σ G s).constr R (value A v s)

/-- 線形延長を基底に適用すると元の木の評価を得る。 -/
private theorem evalLinear_basis (s : σ.SortType) (t : Tree σ G s) :
    evalLinear A v s (basis R σ G s t) = value A v s t :=
  (basis R σ G s).constr_basis R (value A v s) t

/-- 構成14.6b の各節の評価規則を、任意の入力での操作保存に延長する。 -/
private theorem evalLinear_graft (a : Arity σ.SortType)
    (op : (∀ i : TensorPosition a.inputs, Tree σ G i.1) → Tree σ G a.output)
    (p : TensorOperation R A.carrier a)
    (h : ∀ t, value A v a.output (op t) = p (fun i => value A v i.1 (t i)))
    (x : ∀ i : TensorPosition a.inputs, space R σ G i.1) :
    evalLinear A v a.output (graft R (a := a) op x) =
      p (fun i => evalLinear A v i.1 (x i)) := by
  have eq : (evalLinear A v a.output).compMultilinearMap (graft R (a := a) op) =
      p.compLinearMap (fun i => evalLinear A v i.1) := by
    apply Module.Basis.ext_multilinear (fun i : TensorPosition a.inputs => basis R σ G i.1)
    intro t
    rw [LinearMap.compMultilinearMap_apply, graft_basis, evalLinear_basis, h,
      MultilinearMap.compLinearMap_apply]
    exact congrArg p (funext fun i => (evalLinear_basis A v i.1 (t i)).symm)
  exact MultilinearMap.congr_fun eq x

/-- 構成14.6b で任意の生成元の像から得る自由構造の評価射。 -/
def evaluate : free R σ G ⟶ A where
  onSort := evalLinear A v
  preservesTotal f := evalLinear_graft A v (σ.totalArity f) (.total f) (A.total f)
    (fun _ => rfl)
  preservesQuantity q := evalLinear_graft A v (σ.quantityArity q) (.quantity q)
    (A.quantity q) (fun _ => rfl)

/-- 構成14.6b の評価射は葉の上で指定した割当てを復元する。 -/
theorem evaluate_generator (s : σ.SortType) (x : G s) :
    (evaluate A v).onSort s (generator R (σ := σ) (G := G) x) = v s x :=
  evalLinear_basis A v s (.leaf x)

/-- 構成14.6b の一意性。自由構造からの二つの射は生成元上の一致で決まる。 -/
theorem hom_ext {A : TensorStructure R σ} {h k : free R σ G ⟶ A}
    (e : ∀ s (x : G s), h.onSort s (generator R (σ := σ) (G := G) x) =
      k.onSort s (generator R (σ := σ) (G := G) x)) : h = k := by
  apply TensorStructure.Hom.ext
  funext s
  apply (basis R σ G s).ext
  intro t
  induction t with
  | leaf x => exact e _ x
  | total f t ih =>
    rw [← graft_basis R (a := σ.totalArity f) (Tree.total (σ := σ) f) t]
    let x := fun i : TensorPosition (σ.totalArity f).inputs => basis R σ G i.1 (t i)
    exact (h.preservesTotal f x).trans
      ((congrArg (A.total f) (funext ih)).trans (k.preservesTotal f x).symm)
  | quantity q t ih =>
    rw [← graft_basis R (a := σ.quantityArity q) (Tree.quantity (σ := σ) q) t]
    let x := fun i : TensorPosition (σ.quantityArity q).inputs => basis R σ G i.1 (t i)
    exact (h.preservesQuantity q x).trans
      ((congrArg (A.quantity q) (funext ih)).trans (k.preservesQuantity q x).symm)

end SHIGURE.Transport.Multilinear.Tree
