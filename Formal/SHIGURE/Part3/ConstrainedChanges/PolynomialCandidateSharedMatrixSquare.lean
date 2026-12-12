import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedMatrix

/-! # The shared equations recovered from the actual rectangular matrices

## Implementation notes

To glue the shared marks of Theorem 8.6 the chart equations must hold
on the actual carrier maps. The Gamma-Spec identification is injective
even in rank zero and over nonreduced rings.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames

/-- The linear-map classifier detects a square with the prescribed
rank adjustment by its entries in the two ambient frames. -/
private theorem square_of_entries {X : Scheme.{u}} {m n : ℕ} {M N : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ M) (b : Marked.freeModuleSheaf X n ≅ N)
    (same : n = m) (H : M ⟶ N)
    (h : ∀ i j, freeChartLinearMapMatrixEquiv a b H i j = if Fin.cast same i = j then 1 else 0) :
    a.hom ≫ H = (rankFrame same b).hom := by
  cases same
  have eq : freeChartLinearMapMatrixEquiv a b H = 1 := by
    ext i j
    simpa only [Fin.cast_refl, Matrix.one_apply] using h i j
  rw [freeChartLinearMapMatrixEquiv_apply, ← freeSheafLinearMapMatrix_id] at eq
  have id := (freeSheafLinearMapMatrixEquiv X m m).injective eq
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans]
  apply (cancel_mono b.inv).1
  rw [Category.assoc, id, b.hom_inv_id]
  rfl

/-- Reflect a single prescribed entry along the affine ring isomorphism. -/
private theorem reflect_entry {R S : Type u} [CommRing R] [CommRing S] (γ : R ≃+* S)
    {p : Prop} [Decidable p] {x : R} (h : γ.toRingHom x = if p then 1 else 0) :
    x = if p then 1 else 0 := by
  apply γ.injective
  by_cases hp : p
  · rw [if_pos hp, map_one]
    exact h.trans (if_pos hp)
  · rw [if_neg hp, map_zero]
    exact h.trans (if_neg hp)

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

/-- The residual matrix condition on a shared sort implies the actual
generator equation in the given local frames. -/
theorem specFramedShared_square
    (matrix : fixedMatrices fixed rank ((specFreeChartChangeEquiv d e M N F G a H).val.matrices)) :
    ∀ s (hs : s ∈ fixed), (F s).hom ≫ H.onSort s = (rankFrame (rank s hs) (G (a.onSort s))).hom := by
  rw [specFreeChartChangeEquiv_carriers, specFreeChartCarrierNaturalsEquiv_apply,
    freeChartCarrierNaturalsEquiv_apply, ← StateMatrices.toNatural_map, StateMatrices.matrices_toNatural] at matrix
  intro s hs
  apply square_of_entries
  intro i j
  have h := matrix s hs i j
  rw [StateMatrices.map_apply, freeChartCarrierMatricesEquiv_apply] at h
  exact reflect_entry (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv h

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
