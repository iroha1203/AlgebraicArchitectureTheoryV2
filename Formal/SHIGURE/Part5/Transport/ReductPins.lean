import Formal.SHIGURE.Part5.Transport.ReductTerms

/-!
# 構成14.10c　生の比較が固定する名前の宣言制限

## Implementation notes

設定14.9(4) の比較の制限に使う。第8章の名前と全ベクトルの忘却写像の自然性を
使い、許容記録を選ばずに、共有入力・共有出力・固定宣言に対する条件を移す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Reduct

open PolynomialSupportedTerminals Restriction Intertwining

variable {k R : Type u} [CommRing k] [CommRing R]
  {D : Input k} (C : Plan D) {i j : D.Index} {f : Label D R i j}

/-- `Pins` の制限に共通の補題。第8章の名前の忘却が全ベクトルの点と整合すれば、
制限した行列の作用を元の点で計算し、名前の対応の自然性を適用できる。 -/
private theorem pins_of_forget
    {N M : D.Index → D.shape.Vertex → Type u}
    {pos : (a : D.Index) → (v : D.shape.Vertex) → N a v →
      (theory D a v).obj.signature.SortType}
    {loc : (a : D.Index) → (v : D.shape.Vertex) → M a v →
      (theory (smaller C) a v).obj.signature.SortType}
    {A : OriginalNameIndex D.spec D.shape D.same D.original.theory N pos}
    {B : OriginalNameIndex (smaller C).spec D.shape D.same (smaller C).original.theory M loc}
    (h : Pins f A)
    (forget : ∀ (K : Type u) (v : D.shape.Vertex),
      (B.toRankedLabels (smaller C).original.rank_map v).vectors K ⟶
        (A.toRankedLabels D.original.rank_map v).vectors K)
    (hp : ∀ (K : Type u) (v : D.shape.Vertex) (a : D.Index)
        (p : ((B.toRankedLabels (smaller C).original.rank_map v).vectors K).obj a),
      pointForget C a v K ⟨loc a v p.1,p.2⟩ =
        let q := (forget K v).app a p
        ⟨pos a v q.1,q.2⟩) :
    Pins (labelSelect C f) B := by
  intro K _ _ v p
  let F := (A.toRankedLabels D.original.rank_map v).vectors K
  let point : F.obj j → Point D j v K := fun q => ⟨pos j v q.1,q.2⟩
  apply pointForget_injective C j v K
  refine (act_labelSelect C f v K _).trans ?_
  refine (congrArg (act f v K) (hp K v i p)).trans ?_
  refine (h K v ((forget K v).app i p)).trans ?_
  refine (congrArg point (congrFun ((forget K v).naturality f.arrow) p).symm).trans ?_
  exact (hp K v j (((B.toRankedLabels (smaller C).original.rank_map v).vectors K).map
    f.arrow p)).symm

/-- 設定14.9(4) の比較の制限に使う。元の比較が共有入力の全ベクトルを固定すれば、
制限後も残る共有入力の `Pins` が成り立つ。 -/
theorem pins_source (h : Pins f D.original.sharedSource) :
    Pins (labelSelect C f) (smaller C).original.sharedSource := by
  refine pins_of_forget C h (indexedContextSharedSourceLabelsForget D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support) ?_
  intro K v a p
  let L := C.atIndex a
  refine Sigma.ext ?_ ?_
  · exact contextSharedSourceSortAtShape (D.spec a) L.names L.trees L.closed L.sorts L.totals
      L.quantities L.extra L.units D.shape (D.same a) v p.1
  · exact (cast_heq _ p.2).trans (cast_heq _ p.2).symm

/-- 設定14.9(4) の比較の制限に使う。元の比較が共有出力の全ベクトルを固定すれば、
制限後も残る共有出力の `Pins` が成り立つ。 -/
theorem pins_target (h : Pins f D.original.sharedTarget) :
    Pins (labelSelect C f) (smaller C).original.sharedTarget := by
  refine pins_of_forget C h (indexedContextSharedTargetLabelsForget D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support) ?_
  intro K v a p
  let L := C.atIndex a
  refine Sigma.ext ?_ ?_
  · exact contextSharedTargetSortAtShape (D.spec a) L.names L.trees L.closed L.sorts L.totals
      L.quantities L.extra L.units D.shape (D.same a) v p.1
  · exact (cast_heq _ p.2).trans (cast_heq _ p.2).symm

/-- 設定14.9(4) の比較の制限に使う。元の比較が固定宣言の全ベクトルを固定すれば、
制限後も残る固定宣言の `Pins` が成り立つ。 -/
theorem pins_fixed (h : Pins f D.original.fixed) :
    Pins (labelSelect C f) (smaller C).original.fixed := by
  refine pins_of_forget C h (indexedContextFixedLabelsForget D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support) ?_
  intro K v a p
  let L := C.atIndex a
  refine Sigma.ext ?_ ?_
  · exact contextFixedSortAtShape (D.spec a) L.names L.trees L.closed L.sorts L.totals
      L.quantities L.extra L.units D.shape (D.same a) v p.1
  · exact (cast_heq _ p.2).trans (cast_heq _ p.2).symm

end SHIGURE.Transport.Constraint.Reduct
