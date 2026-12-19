import Formal.SHIGURE.Part5.Transport.ConstraintLabel
import Formal.SHIGURE.Part5.Transport.ConstraintRaw
import Formal.SHIGURE.Part5.Transport.ConstraintMatrices

/-!
# 構成14.10c　許容部分の比較を全行列成分で照合する

## Implementation notes

定義8.5 の比較から元の翻訳同型と全基底変換を取り出す。この組が比較を決定するので、
係数変更との一致を行列成分で検査できる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]

open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialIndexedEndpointMatrices

variable [Algebra k R] [Algebra k S] (D : Input k)

/-- 正規形の比較が表す翻訳同型と全ての比較行列。 -/
def normalLabel {x y : Record D R} (a : x ⟶ y) :
    Label D R ((normal D R).symm x).val.index ((normal D R).symm y).val.index :=
  ⟨a.index,indexedCandidateBasis D.spec D.shape D.same D.original a⟩

/-- 頂点の階数表示を揃える操作では行列が失われない。 -/
private theorem cast_injective {σ : Type u} {m n : σ → ℕ} (h : n = m) :
    Function.Injective (reindex (R := R) id (m := m) (n := n) (congrFun h)) := by
  intro a b e
  funext s
  exact (rankCast (congrFun h s)).injective (congrFun e s)

/-- 同じ添字比較で全頂点の行列が等しい二つの比較は、保存式の証明によらず一致する。 -/
private theorem data_ext {x y : IndexedDiagramCandidate D.spec R} :
    letI := indexedCandidateGroupoid (R := R) D.spec D.shape D.same D.original
    ∀ (a b : x ⟶ y), a.index = b.index →
      (∀ v, (a.states v).matrices = (b.states v).matrices) → a = b := by
  letI := indexedCandidateGroupoid (R := R) D.spec D.shape D.same D.original
  rintro ⟨⟨i,f⟩,_⟩ ⟨⟨j,g⟩,_⟩ e h
  change i = j at e
  subst j
  apply MatrixComparison.ext
  apply MatrixData.ext
  · rfl
  exact heq_of_eq (funext fun v => ModelBasisComparison.ext (h v))

/-- 成分の一致は元の比較そのものの一致を意味する。 -/
theorem normalLabel_injective {x y : Record D R} :
    Function.Injective (normalLabel D (x := x) (y := y)) := by
  intro a b h
  let c : IndexedDiagramCandidate D.spec R := x
  apply data_ext D a b (congrArg Label.arrow h)
  intro v
  exact cast_injective (modelAtShape_rank (D.spec c.1) D.shape (D.same c.1) c.2.toSemantic v)
    (congrFun (congrArg Label.basis h) v)

/-- 任意の正規形間の比較で、係数変更の作用は生記録の比較と同じ成分写像となる。 -/
theorem normalLabel_change (b : R →ₐ[k] S) {x y : Record D R} (a : x ⟶ y) :
    normalLabel D ((comparisons D b).send a) = (normalLabel D a).map b.toRingHom := by
  apply Label.ext
  · exact indexedCandidateCoefficientFunctor_map_index D.spec D.shape D.same D.original b a
  · exact funext fun v => (comparison_matrices D b a v).1

end SHIGURE.Transport.Constraint
