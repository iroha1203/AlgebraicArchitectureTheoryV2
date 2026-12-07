import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonGeneratorMatrix

/-! # The actual generator square from the original rectangular matrices -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateComparisonFrames RealizationFamilies

/-- The original equalities of row and column ranks transport the rectangular matrix. -/
def rankCastMatrix {R : Type u} {m n m' n' : ℕ} (source : m' = m) (target : n' = n)
    (K : Matrix (Fin n') (Fin m') R) : Matrix (Fin n) (Fin m) R :=
  cast (congrArg₂ (fun n m => Matrix (Fin n) (Fin m) R) target source) K

private theorem matrix_rankSortTransport {X : Scheme.{u}} {τ : Type u}
    (B : τ → X.Modules) (n : τ → ℕ) (b : ∀ t, Marked.freeModuleSheaf X (n t) ≅ B t)
    {m m' L : ℕ} {A : X.Modules} (a : Marked.freeModuleSheaf X m' ≅ A)
    {s t : τ} (hsort : s = t) (source : m' = m) (target : n s = L) (K : A ⟶ B t) :
    freeChartLinearMapMatrixEquiv (rankFrame source a) (rankFrame target (b s))
      (K ≫ eqToHom (congrArg B hsort.symm)) =
    rankCastMatrix source ((congrArg n hsort.symm).trans target)
      (freeChartLinearMapMatrixEquiv a (b t) K) := by
  cases hsort
  cases source
  cases target
  simp only [rankCastMatrix, rankFrame, eqToIso_refl, Iso.refl_trans, eqToHom_refl,
    Category.comp_id, cast_eq]

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (r : cover.I₀) (e : P.shape.Edge) (e' : Q.shape.Edge)
    (a : Interpretation (P.theory e.1) (Q.theory e'.1))
    (b : Interpretation (P.theory e.2.1) (Q.theory e'.2.1))
    (ranksA : ∀ s, Q.rank e'.1 (a.onSort s) = P.rank e.1 s)
    (ranksB : ∀ s, Q.rank e'.2.1 (b.onSort s) = P.rank e.2.1 s)
    (α : P.theory e.1 ≅ Q.theory e'.1) (β : P.theory e.2.1 ≅ Q.theory e'.2.1)
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (q : Theory.ofInterpretation (P.interpretation e) ≫ β.hom =
      α.hom ≫ Theory.ofInterpretation (Q.interpretation e'))
    (GA : ChartVertexGL D E r e.1 e'.1 a ranksA)
    (GB : ChartVertexGL D E r e.2.1 e'.2.1 b ranksB)

local notation "sortEq" => polynomialComparisonSortEq
  (i := P.interpretation e) (j := Q.interpretation e') (a := a) (b := b) α β ha hb q

/-- The original raw generator condition compares both original rectangular
matrices in the two specified vertex GL families. Only the rank and sort
transports prescribed by the original translation are used. -/
def ChartGeneratorMatrixSquare : Prop :=
  ∀ s : (P.signature e.1).SortType,
    let t := (P.interpretation e).onSort s
    (GB.matrices t).val * ((D.chartNativeData r).edge e).val.matrices s =
      rankCastMatrix (ranksA s) ((congrArg (Q.rank e'.2.1) (sortEq s).symm).trans (ranksB t))
        (((E.chartNativeData r).edge e').val.matrices (a.onSort s)) * (GA.matrices s).val

/-- Every original generator satisfying the raw matrix comparison gives the
actual whole local square of the original H, including the target sort cast.
The same vertex endpoints are used at every incidence. -/
theorem chartGeneratorRawSquare_of_matrix
    (raw : ChartGeneratorMatrixSquare D E r e e' a b ranksA ranksB α β ha hb q GA GB) :
    SheafPolynomialRawComparisonSquare α β ha hb (D.edge e r) (E.edge e' r) q
      (D.chartVertexEndpoint E r e.1 e'.1 a ranksA GA,
        D.chartVertexEndpoint E r e.2.1 e'.2.1 b ranksB GB) := by
  intro s
  let t := (P.interpretation e).onSort s
  let a₀ := D.frame r e.1 s
  let b₀ := D.frame r e.2.1 t
  let a₁ := rankFrame (ranksA s) (E.frame r e'.1 (a.onSort s))
  let b₁ := rankFrame (ranksB t) (E.frame r e'.2.1 (b.onSort t))
  let H := (D.edge e r).onSort s
  let K := (E.edge e' r).onSort (a.onSort s)
  let L := K ≫ eqToHom (congrArg (E.model r e'.2.1).str.carrier (sortEq s).symm)
  have readA : ((D.chartVertexEndpoint E r e.1 e'.1 a ranksA GA).onSort s).hom =
      (frameGL a₀ a₁ (GA.matrices s)).hom := by
    have read := D.chartVertexEndpoint_onSort_gl E r e.1 e'.1 a ranksA GA s
    rw [E.targetFrame_rankFrame (P := P) e.1 e'.1 a ranksA r s] at read
    exact read
  have readB : ((D.chartVertexEndpoint E r e.2.1 e'.2.1 b ranksB GB).onSort t).hom =
      (frameGL b₀ b₁ (GB.matrices t)).hom := by
    have read := D.chartVertexEndpoint_onSort_gl E r e.2.1 e'.2.1 b ranksB GB t
    rw [E.targetFrame_rankFrame (P := P) e.2.1 e'.2.1 b ranksB r t] at read
    exact read
  have readH : freeChartLinearMapMatrixEquiv a₀ b₀ H =
      ((D.chartNativeData r).edge e).val.matrices s := D.edge_framed_matrix r e s
  let outRank := (congrArg (Q.rank e'.2.1) (sortEq s).symm).trans (ranksB t)
  have readL : freeChartLinearMapMatrixEquiv a₁ b₁ L =
      rankCastMatrix (ranksA s) outRank (((E.chartNativeData r).edge e').val.matrices (a.onSort s)) :=
    (matrix_rankSortTransport (E.model r e'.2.1).str.carrier (Q.rank e'.2.1) (E.frame r e'.2.1)
      (E.frame r e'.1 (a.onSort s)) (sortEq s) (ranksA s) (ranksB t) K).trans
      (congrArg (rankCastMatrix (ranksA s) outRank) (E.edge_framed_matrix r e' (a.onSort s)))
  have matrix : (GB.matrices t).val * freeChartLinearMapMatrixEquiv a₀ b₀ H =
      freeChartLinearMapMatrixEquiv a₁ b₁ L * (GA.matrices s).val := by
    rw [readH, readL]
    exact raw s
  have square := frameGL_rectangularSquare a₀ b₀ a₁ b₁ H L (GA.matrices s) (GB.matrices t) matrix
  change H ≫ ((D.chartVertexEndpoint E r e.2.1 e'.2.1 b ranksB GB).onSort t).hom =
    (((D.chartVertexEndpoint E r e.1 e'.1 a ranksA GA).onSort s).hom ≫ K) ≫
      eqToHom (congrArg (E.model r e'.2.1).str.carrier (sortEq s).symm)
  rw [readA, readB, Category.assoc]
  exact square

/-- Read the original rectangular generator equation back from the actual local
square, using the same two endpoint isomorphisms and the prescribed sort cast. -/
theorem chartGeneratorMatrixSquare_of_rawSquare
    (square : SheafPolynomialRawComparisonSquare α β ha hb (D.edge e r) (E.edge e' r) q
      (D.chartVertexEndpoint E r e.1 e'.1 a ranksA GA,
        D.chartVertexEndpoint E r e.2.1 e'.2.1 b ranksB GB)) :
    ChartGeneratorMatrixSquare D E r e e' a b ranksA ranksB α β ha hb q GA GB := by
  intro s
  let t := (P.interpretation e).onSort s
  let a₀ := D.frame r e.1 s
  let b₀ := D.frame r e.2.1 t
  let a₁ := rankFrame (ranksA s) (E.frame r e'.1 (a.onSort s))
  let b₁ := rankFrame (ranksB t) (E.frame r e'.2.1 (b.onSort t))
  let H := (D.edge e r).onSort s
  let K := (E.edge e' r).onSort (a.onSort s)
  let L := K ≫ eqToHom (congrArg (E.model r e'.2.1).str.carrier (sortEq s).symm)
  have readA : ((D.chartVertexEndpoint E r e.1 e'.1 a ranksA GA).onSort s).hom =
      (frameGL a₀ a₁ (GA.matrices s)).hom := by
    have read := D.chartVertexEndpoint_onSort_gl E r e.1 e'.1 a ranksA GA s
    rw [E.targetFrame_rankFrame (P := P) e.1 e'.1 a ranksA r s] at read
    exact read
  have readB : ((D.chartVertexEndpoint E r e.2.1 e'.2.1 b ranksB GB).onSort t).hom =
      (frameGL b₀ b₁ (GB.matrices t)).hom := by
    have read := D.chartVertexEndpoint_onSort_gl E r e.2.1 e'.2.1 b ranksB GB t
    rw [E.targetFrame_rankFrame (P := P) e.2.1 e'.2.1 b ranksB r t] at read
    exact read
  have readH : freeChartLinearMapMatrixEquiv a₀ b₀ H =
      ((D.chartNativeData r).edge e).val.matrices s := D.edge_framed_matrix r e s
  let outRank := (congrArg (Q.rank e'.2.1) (sortEq s).symm).trans (ranksB t)
  have readL : freeChartLinearMapMatrixEquiv a₁ b₁ L =
      rankCastMatrix (ranksA s) outRank (((E.chartNativeData r).edge e').val.matrices (a.onSort s)) :=
    (matrix_rankSortTransport (E.model r e'.2.1).str.carrier (Q.rank e'.2.1) (E.frame r e'.2.1)
      (E.frame r e'.1 (a.onSort s)) (sortEq s) (ranksA s) (ranksB t) K).trans
      (congrArg (rankCastMatrix (ranksA s) outRank) (E.edge_framed_matrix r e' (a.onSort s)))
  have actual := square s
  change H ≫ ((D.chartVertexEndpoint E r e.2.1 e'.2.1 b ranksB GB).onSort t).hom =
    (((D.chartVertexEndpoint E r e.1 e'.1 a ranksA GA).onSort s).hom ≫ K) ≫
      eqToHom (congrArg (E.model r e'.2.1).str.carrier (sortEq s).symm) at actual
  rw [readA, readB, Category.assoc] at actual
  have matrix := (frameGL_rectangularSquare_iff a₀ b₀ a₁ b₁ H L
    (GA.matrices s) (GB.matrices t)).1 actual
  rw [readH, readL] at matrix
  exact matrix

/-- The same original rectangular matrix relation and actual generator
square classify the specified endpoint isomorphisms. -/
theorem chartGeneratorRawSquare_iff_matrix :
    SheafPolynomialRawComparisonSquare α β ha hb (D.edge e r) (E.edge e' r) q
      (D.chartVertexEndpoint E r e.1 e'.1 a ranksA GA,
        D.chartVertexEndpoint E r e.2.1 e'.2.1 b ranksB GB) ↔
    ChartGeneratorMatrixSquare D E r e e' a b ranksA ranksB α β ha hb q GA GB :=
  ⟨chartGeneratorMatrixSquare_of_rawSquare D E r e e' a b ranksA ranksB α β ha hb q GA GB,
    chartGeneratorRawSquare_of_matrix D E r e e' a b ranksA ranksB α β ha hb q GA GB⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
