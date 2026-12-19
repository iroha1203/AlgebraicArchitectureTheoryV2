import Formal.SHIGURE.Part5.Transport.ConstraintNormalLabel

/-!
# 構成14.10c　正規形の行列比較の単位と積

## Implementation notes

行列の表示を、自然なモデルが持つ階数から指定された階数に戻す。
翻訳で引き戻した行列とこの同定との交換を先に示す。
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

open PolynomialIndexedMatrixComparisons PolynomialIndexedBasisReindex

/-- 同じ階数の二つの表示で、行列の積と翻訳による引き戻しが一致する。 -/
private theorem reindex_product {σ τ : Type u} {m m' : σ → ℕ} {n n' : τ → ℕ}
    (u : m = m') (w : n = n') (f : σ → τ) (h : ∀ s, n (f s) = m s)
    (h' : ∀ s, n' (f s) = m' s) (g : PolynomialBasisFamily R m)
    (l : PolynomialBasisFamily R n) :
    reindex id (congrFun u) (reindex f h l * g) =
      reindex f h' (reindex id (congrFun w) l) * reindex id (congrFun u) g := by
  subst m' n'
  rfl

variable [Algebra k R] (D : Input k)

/-- 許容部分の恒等比較の行列。 -/
theorem normalLabel_id (x : Record D R) :
    normalLabel D (𝟙 x) = Label.identity D R ((normal D R).symm x).val.index := by
  apply Label.ext
  · rfl
  funext v
  let c : IndexedDiagramCandidate D.spec R := x
  have e := candidateGroupoid_id_states_matrices
    D.original.theory.toTheoryIndex (D.original.nativeData (R := R))
    (originalRanks D.spec D.shape D.same D.original) _ (indexedCandidateObject D.spec) c v
  exact (congrArg (reindex id (congrFun
    (modelAtShape_rank (D.spec c.1) D.shape (D.same c.1) c.2.toSemantic v))) e).trans
      (reindex_one _ _)

/-- 許容部分の積を全生記録と同じ行列積として読む。 -/
theorem normalLabel_comp {x y z : Record D R} (a : x ⟶ y) (b : y ⟶ z) :
    normalLabel D (a ≫ b) = (normalLabel D a).trans (normalLabel D b) := by
  apply Label.ext
  · rfl
  funext v
  let c : IndexedDiagramCandidate D.spec R := x
  let d : IndexedDiagramCandidate D.spec R := y
  let l : IndexedDiagramCandidate D.spec R := z
  have e := candidateGroupoid_comp_states_matrices
    D.original.theory.toTheoryIndex (D.original.nativeData (R := R))
    (originalRanks D.spec D.shape D.same D.original) _ (indexedCandidateObject D.spec) c d l a b v
  have u := modelAtShape_rank (D.spec c.1) D.shape (D.same c.1) c.2.toSemantic v
  have w := modelAtShape_rank (D.spec d.1) D.shape (D.same d.1) d.2.toSemantic v
  exact (congrArg (reindex id (congrFun u)) e).trans
    (reindex_product u w (Theory.sortMap (D.original.theory.map a.index v).hom)
      (vertexRank (D := indexedCandidateObject D.spec c) (E := indexedCandidateObject D.spec d)
        D.original.theory.toTheoryIndex (D.original.nativeData (R := R))
        (originalRanks D.spec D.shape D.same D.original) a.index v)
      (D.original.rank_map a.index v) (a.states v).matrices (b.states v).matrices)


/-- 許容部分で比較を逆にしてから取り出すと、逆の翻訳での逆行列になる。 -/
theorem normalLabel_inv {x y : Record D R} (a : x ⟶ y) :
    normalLabel D (inv a) = (normalLabel D a).symm := by
  have e := normalLabel_comp D a (inv a)
  rw [IsIso.hom_inv_id, normalLabel_id] at e
  calc
    normalLabel D (inv a) = ((normalLabel D a).symm.trans (normalLabel D a)).trans
        (normalLabel D (inv a)) := by rw [Label.symm_trans, Label.identity_trans]
    _ = (normalLabel D a).symm := by rw [Label.trans_assoc, ← e, Label.trans_identity]

end SHIGURE.Transport.Constraint
