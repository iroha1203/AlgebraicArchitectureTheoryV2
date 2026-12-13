import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialComparisonStateSquare

/-! # Rectangular matrices of an original mixed generator on one chart

## Implementation notes

Both mixed changes and all four frames already live on the same scheme. The
original quotient theory square supplies the only target sort transport. The
same literal ordered products reflect the original raw sheaf generator square.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateComparisonFrames

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges RealizationFamilies

variable {X : Scheme.{u}} {S T S' T' : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
    [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
    {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
    {dA' : SheafPolynomialDegreeBounds S'.signature} {dB' : SheafPolynomialDegreeBounds T'.signature}
    {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X T n dB}
    {A' : SheafPolynomialModel X S' m' dA'} {B' : SheafPolynomialModel X T' n' dB'}
    {a : Interpretation S S'} {b : Interpretation T T'}
    {i : Interpretation S T} {j : Interpretation S' T'}

/-- Use the theory square of Definition 8.5 to align the target generator's output sort for the
rectangular matrix product. -/
private def targetCarrierMap (K : SheafPolynomialChange j A' B') (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
    (s : S.signature.SortType) : A'.str.carrier (a.onSort s) ⟶ B'.str.carrier (b.onSort (i.onSort s)) :=
  K.onSort (a.onSort s) ≫ eqToHom (congrArg B'.str.carrier (polynomialComparisonSortEq α β ha hb q s).symm)

variable (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B')
    (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
    (L : ∀ s, Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (R : ∀ t, Marked.freeModuleSheaf X (n t) ≅ B.str.carrier t)
    (L' : ∀ s, Marked.freeModuleSheaf X (m s) ≅ A'.str.carrier (a.onSort s))
    (R' : ∀ t, Marked.freeModuleSheaf X (n t) ≅ B'.str.carrier (b.onSort t))
    (G : ∀ s, Matrix.GeneralLinearGroup (Fin (m s)) Γ(X, ⊤))
    (F : ∀ t, Matrix.GeneralLinearGroup (Fin (n t)) Γ(X, ⊤))

/-- The actual chart GLs satisfy the literal ordered product at every original sort. -/
def chartGeneratorMatrixSquare : Prop :=
  ∀ s, let t := i.onSort s
    (F t).val * freeChartLinearMapMatrixEquiv (L s) (R t) (H.onSort s) =
      freeChartLinearMapMatrixEquiv (L' s) (R' t) (targetCarrierMap K α β ha hb q s) * (G s).val

/-- These chart products reflect exactly the mixed square for the actual evaluated GLs. -/
theorem chartGeneratorMatrixSquare_iff
    (c : SheafPolynomialEndpointIso a A A') (d : SheafPolynomialEndpointIso b B B')
    (readG : ∀ s, c.onSort s = frameGL (L s) (L' s) (G s))
    (readF : ∀ t, d.onSort t = frameGL (R t) (R' t) (F t)) :
    chartGeneratorMatrixSquare α β ha hb H K q L R L' R' G F ↔
      SheafPolynomialRawComparisonSquare α β ha hb H K q (c, d) := by
  unfold chartGeneratorMatrixSquare SheafPolynomialRawComparisonSquare
  apply forall_congr'
  intro s
  rw [readG s, readF (i.onSort s)]
  simp only [Category.assoc]
  exact (frameGL_rectangularSquare_iff (L s) (R (i.onSort s)) (L' s) (R' (i.onSort s))
    (H.onSort s) (targetCarrierMap K α β ha hb q s) (G s) (F (i.onSort s))).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateComparisonFrames
