import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChanges

/-! # Shared basis matrices from original equations between actual frames -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames

/-- Turn a commuting frame square at equal ranks into the identity entries required on shared sorts
by Definition 8.5. -/
private theorem frameSquare_matrix {X : Scheme.{u}} {m n : ℕ} {M N : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ M) (b : Marked.freeModuleSheaf X n ≅ N)
    (same : n = m) (H : M ⟶ N) (square : a.hom ≫ H = (rankFrame same b).hom)
    (i : Fin n) (j : Fin m) :
    freeChartLinearMapMatrixEquiv a b H i j = if Fin.cast same i = j then 1 else 0 := by
  cases same
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans] at square
  have identity : a.hom ≫ H ≫ b.inv = 𝟙 _ :=
    (Category.assoc a.hom H b.inv).symm.trans
      ((congrArg (fun h => h ≫ b.inv) square).trans b.hom_inv_id)
  have matrix : freeChartLinearMapMatrixEquiv a b H = 1 :=
    (freeChartLinearMapMatrixEquiv_apply a b H).trans
      ((congrArg (freeSheafLinearMapMatrixEquiv X m m) identity).trans (freeSheafLinearMapMatrix_id X m))
  calc
    _ = (1 : Matrix (Fin m) (Fin m) Γ(X, ⊤)) i j := congrArg (fun G => G i j) matrix
    _ = _ := Matrix.one_apply

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (M : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
    (N : SheafPolynomialModel (Spec (.of R)) T n e.toSheaf)
    (F : ∀ s, Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ M.str.carrier s)
    (G : ∀ s, Marked.freeModuleSheaf (Spec (.of R)) (n s) ≅ N.str.carrier s)
    (a : Interpretation S T) (H : SheafPolynomialChange a M N)
    (fixed : Set S.signature.SortType) (rank : ∀ s ∈ fixed, n (a.onSort s) = m s)

/-- The geometric frame squares imply the exact identity matrix
restrictions of the preserving original generator on Spec R. -/
theorem specFramedShared_matrix
    (square : ∀ s (hs : s ∈ fixed),
      (F s).hom ≫ H.onSort s = (rankFrame (rank s hs) (G (a.onSort s))).hom) :
    fixedMatrices fixed rank ((specFreeChartChangeEquiv d e M N F G a H).val.matrices) := by
  rw [specFreeChartChangeEquiv_carriers, specFreeChartCarrierNaturalsEquiv_apply,
    freeChartCarrierNaturalsEquiv_apply, ← StateMatrices.toNatural_map, StateMatrices.matrices_toNatural]
  apply fixedMatrices_map
  intro s hs i j
  rw [freeChartCarrierMatricesEquiv_apply]
  exact frameSquare_matrix (F s) (G (a.onSort s)) (rank s hs) (H.onSort s) (square s hs) i j

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
