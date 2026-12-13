import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonRefinementFrames

/-! # Full GLs between the two actual charts -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open RealizationFamilies PolynomialCandidateComparisonFrames

variable {X : Scheme.{u}} {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds U.signature}
    (A : SheafPolynomialModel X S m dA) (B : SheafPolynomialModel X U n dB)
    (a : Interpretation S U) (R : FppfCover.{u,u} X)
    (source : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (m s) ≅
      ((A.pullback (R.f r)).str.carrier s))
    (target : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (m s) ≅
      ((B.pullback (R.f r)).str.carrier (a.onSort s)))

/-- Use the chosen equal-rank chart frames to convert the Theorem 8.6 carrier isomorphisms to full
matrices. -/
private def frameEquiv (r : R.I₀) :=
  freeChartCarrierIsoBasisEquiv m ((A.pullback (R.f r)).str.carrier)
    (fun s => (B.pullback (R.f r)).str.carrier (a.onSort s)) (source r) (target r)

/-- The full vertex GLs preserve the original primitive operations when
evaluated between the two actual framed pullback models. -/
structure ChartGL (r : R.I₀) where
  matrices : PolynomialBasisFamily Γ(R.X r, ⊤) m
  preserves : SheafPolynomialPreserves a (A.pullback (R.f r)) (B.pullback (R.f r))
    (fun s => (((frameEquiv A B a R source target r).symm matrices) s).hom)

namespace ChartGL

variable {A B a R source target} {r : R.I₀}

/-- Full matrices determine the local comparison once its preservation
equations hold. -/
theorem ext {G H : ChartGL A B a R source target r} (h : G.matrices = H.matrices) : G = H := by
  cases G
  cases H
  cases h
  rfl

/-- Evaluate the actual matrix and inverse matrix in the two frames. -/
def evaluate (G : ChartGL A B a R source target r) :
    SheafPolynomialEndpointIso a (A.pullback (R.f r)) (B.pullback (R.f r)) :=
  ⟨(frameEquiv A B a R source target r).symm G.matrices, G.preserves⟩

/-- Evaluation has the same forward and inverse GL maps in the two original
frames. -/
theorem evaluate_onSort (G : ChartGL A B a R source target r) (s : S.signature.SortType) :
    G.evaluate.onSort s = frameGL (source r s) (target r s) (G.matrices s) := rfl

/-- Read the full matrix and inverse matrix in the two actual frames. -/
def read (c : SheafPolynomialEndpointIso a (A.pullback (R.f r)) (B.pullback (R.f r))) :
    ChartGL A B a R source target r where
  matrices := frameEquiv A B a R source target r c.onSort
  preserves := by
    rw [Equiv.symm_apply_apply]
    exact c.preserves

/-- Actual endpoint evaluation and matrix extraction are inverse on a chart. -/
def chartEquiv :
    ChartGL A B a R source target r ≃
      SheafPolynomialEndpointIso a (A.pullback (R.f r)) (B.pullback (R.f r)) where
  toFun := evaluate
  invFun := read
  left_inv G := ext (Equiv.apply_symm_apply _ G.matrices)
  right_inv c := SheafPolynomialEndpointIso.ext (Equiv.symm_apply_apply _ c.onSort)

end ChartGL

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
