import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedChartGL

/-! # Rows of a comparison along the original sort map

## Implementation notes

Keep the source column unchanged. Only the row index uses
the prescribed equality of ranks along the translation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open RealizationFamilies.Quotient PolynomialCandidateComparisonFrames SemanticChanges MvPolynomial

/-- Definition 8.5. A GL component in the translated frames
has the given entries after reindexing its rows. -/
theorem translatedFrameMatrix {X : Scheme.{u}} {A B : X.Modules} {m n : ℕ}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X n ≅ B)
    (h : n = m) (G : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤)) :
    freeChartLinearMapMatrixEquiv a b (frameGL a (rankFrame h b) G).hom =
      G.val.submatrix (Fin.cast h) id := by
  cases h
  let c := (freeSheafAutomorphismMulEquiv X m).symm G
  rw [freeChartLinearMapMatrixEquiv_apply]
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans]
  change freeSheafLinearMapMatrixEquiv X m m
    (a.hom ≫ (a.symm ≪≫ c ≪≫ b).hom ≫ b.inv) = G.val
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact (freeSheafLinearMapMatrix_automorphism X m c).trans
    (congrArg Units.val ((freeSheafAutomorphismMulEquiv X m).apply_symm_apply G))

/-- Definition 8.5. The rectangular family of the comparison is
computed from the individual GLs and the original rank equality. -/
def translatedMatrices {R : Type u} [CommRing R] {σ τ : Type u}
    {m : σ → ℕ} {n : τ → ℕ} (f : σ → τ) (ranks : ∀ s, n (f s) = m s)
    (G : PolynomialBasisFamily R m) : StateMatrices R f m n :=
  fun s => (G s).val.submatrix (Fin.cast (ranks s)) id

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
