import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterMatrix

/-! # Literal rectangular generator matrices in the actual cover frames -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal
open PolynomialCandidatePointOverlap PolynomialCandidateComparisonFrames
open RealizationFamilies

/-- Use the affine sections isomorphism to read each framed carrier map over its base ring for Lemma
8.4. -/
private theorem specCarrierMatrix {R : Type u} [CommRing R] {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (A : sig.SortType → (Spec (.of R)).Modules) (B : tau.SortType → (Spec (.of R)).Modules)
    (a : ∀ s, Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A s)
    (b : ∀ t, Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B t)
    (i : sig.SortType → tau.SortType) (H : ∀ s, A s ⟶ B (i s)) (s) :
    (specFreeChartCarrierNaturalsEquiv m n A B a b i H).matrices s =
      (freeChartLinearMapMatrixEquiv (a s) (b (i s)) (H s)).map
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom := by
  rw [specFreeChartCarrierNaturalsEquiv_apply, NaturalLinearStateFamily.matrices_semanticBaseChange,
    freeChartCarrierNaturalsEquiv_apply, StateMatrices.matrices_toNatural]
  ext j k
  rw [StateMatrices.map_apply, Matrix.map_apply, freeChartCarrierMatricesEquiv_apply]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left} (D : RawPairwiseGL P T cover)

/-- Every actual mixed edge on a cover member has the original rectangular
matrix in its two canonical pulled chart frames. -/
theorem edge_framed_matrix (r : cover.I₀) (e : P.shape.Edge) (s : (P.signature e.1).SortType) :
    freeChartLinearMapMatrixEquiv (D.frame r e.1 s) (D.frame r e.2.1 ((P.interpretation e).onSort s))
      ((D.edge e r).onSort s) = ((D.chartNativeData r).edge e).val.matrices s := by
  let L := D.chartNativeData r
  let A := Realization.model L e.1
  let B := Realization.model L e.2.1
  let a := Realization.frame L e.1
  let b := Realization.frame L e.2.1
  let f := (cover.X r).toSpecΓ
  let H := Realization.edge L e
  let t := (P.interpretation e).onSort s
  let C := freeChartLinearMapMatrixEquiv (a s) (b t) (H.onSort s)
  have read : C.map (Scheme.ΓSpecIso (.of Γ(cover.X r, ⊤))).commRingCatIsoToRingEquiv.toRingHom =
      (L.edge e).val.matrices s :=
    (specCarrierMatrix (P.rank e.1) (P.rank e.2.1) A.str.carrier B.str.carrier a b
      (P.interpretation e).onSort H.onSort s).symm.trans
      (congrArg (fun h : NaturalLinearStateFamily Γ(cover.X r, ⊤) (P.interpretation e).onSort
        (P.rank e.1) (P.rank e.2.1) => h.matrices s) (Realization.edge_family L e))
  have pull := framedPullbackMap (P.rank e.1) (P.rank e.2.1)
    A.str.carrier B.str.carrier a b f s t (H.onSort s)
  rw [freeChartLinearMapMatrixEquiv_apply]
  change freeSheafLinearMapMatrixEquiv (cover.X r) (P.rank e.1 s) (P.rank e.2.1 t)
    ((D.frame r e.1 s).hom ≫ (D.edge e r).onSort s ≫ (D.frame r e.2.1 t).inv) = _
  have normalized : (D.frame r e.1 s).hom ≫ (D.edge e r).onSort s ≫ (D.frame r e.2.1 t).inv =
      canonicalFreePull f (P.rank e.1 s) (P.rank e.2.1 t) ((a s).hom ≫ H.onSort s ≫ (b t).inv) := pull
  rw [normalized, canonicalFreePull_matrix]
  change C.map f.appTop.hom = _
  calc
    _ = C.map (Scheme.ΓSpecIso (.of Γ(cover.X r, ⊤))).commRingCatIsoToRingEquiv.toRingHom := by
      ext j k
      change (cover.X r).toSpecΓ.appTop.hom (C j k) =
        (Scheme.ΓSpecIso (.of Γ(cover.X r, ⊤))).commRingCatIsoToRingEquiv (C j k)
      rw [Scheme.toSpecΓ_appTop]
      rfl
    _ = _ := read

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
