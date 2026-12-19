import Formal.SHIGURE.Part5.Transport.ConstraintTensorCriterion

/-!
# 構成14.10c　図式の原始操作と量のテンソル判定

## Implementation notes

第7章の自然族を実際の入力割当てで評価し、第4章の `TensorOperation` と比較する。
同じ出力座標を全ての代数で調べると、形式多項式の判定を第8章の有界係数へ戻せる。
-/

open SHIGURE.PolynomialRealizations SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialNaturalMaps
open MvPolynomial

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

variable {R : Type u} [CommRing R]

/-- テンソル演算の出力座標へ射影し、全代数での判定を各原始宣言に適用する。 -/
private theorem support_of_operation {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (a : Arity sig.SortType)
    (p : NaturalMap R (InputCoordinate rank a.inputs) (ULift.{u} (Fin (rank a.output))))
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S],
      ∃ F : TensorOperation S (fun s => ModuleCat.of S (Fin (rank s) → S)) a,
        ∀ z : Assignment (fun s => Fin (rank s) → S) a.inputs,
          F (fun i => z i.2) = fun j => p.app S (assignmentCoordinatesEquiv rank S _ z) ⟨j⟩)
    (j : Fin (rank a.output)) : ∀ m ∈ (extract p ⟨j⟩).support, OnePerInput m := by
  apply (support_iff_multilinear _).mpr
  intro S _ _
  obtain ⟨F, hF⟩ := h S
  let L : (Fin (rank a.output) → S) →ₗ[S] S := LinearMap.proj j
  refine ⟨L.compMultilinearMap F, ?_⟩
  intro y
  let z : Assignment (fun s => Fin (rank s) → S) a.inputs := ⟨fun {s} i => y ⟨s, i⟩⟩
  exact (congrFun (hF z) j).trans
    (evaluate_extract_apply p S (assignmentCoordinatesEquiv rank S _ z) ⟨j⟩).symm

/-- 構成14.10c の有限方程式によるテンソル条件は、定義8.5 の全ての頂点で
元の操作と量が任意のテスト代数上でテンソル演算になることと同値である。 -/
theorem isTensor_iff {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (x : P.RawData R) :
    IsTensor x ↔ ∀ (v : P.shape.Vertex) (S : Type u) [CommRing S] [Algebra R S],
      (∀ f, ∃ F : TensorOperation S (fun s => ModuleCat.of S (Fin (P.rank v s) → S))
          ((P.signature v).totalArity f),
        ∀ z : Assignment (fun s => Fin (P.rank v s) → S) ((P.signature v).totalArity f).inputs,
          F (fun i => z i.2) = ((x.vertex v).toStructure S).total f z) ∧
      (∀ q, ∃ F : TensorOperation S (fun s => ModuleCat.of S (Fin (P.rank v s) → S))
          ((P.signature v).quantityArity q),
        ∀ z : Assignment (fun s => Fin (P.rank v s) → S) ((P.signature v).quantityArity q).inputs,
          F (fun i => z i.2) = ((x.vertex v).toStructure S).quantity q z) := by
  constructor
  · intro h v S _ _
    exact ⟨fun f => ⟨(h.realization v S).total f, h.realization_total v S f⟩,
      fun q => ⟨(h.realization v S).quantity q, h.realization_quantity v S q⟩⟩
  · rintro h v (⟨f, j, m⟩ | ⟨q, j, m⟩) bad
    · have support := support_of_operation (sig := P.signature v) (P.rank v)
        ((P.signature v).totalArity f) ((x.vertex v).total f) (fun S _ _ => (h v S).1 f) j m.val
      rw [← boundedPrimitivePolynomialEquiv_total_coeff (P.degree v) (x.coefficients v) f j m]
      by_contra hn
      exact bad (support (mem_support_iff.mpr hn))
    · have support := support_of_operation (sig := P.signature v) (P.rank v)
        ((P.signature v).quantityArity q) ((x.vertex v).quantity q) (fun S _ _ => (h v S).2 q) j m.val
      rw [← boundedPrimitivePolynomialEquiv_quantity_coeff (P.degree v) (x.coefficients v) q j m]
      by_contra hn
      exact bad (support (mem_support_iff.mpr hn))

end SHIGURE.Transport.Constraint.Tensor
