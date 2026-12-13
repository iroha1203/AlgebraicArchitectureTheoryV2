import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedChartGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMarkedSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonPinMatrix

/-! # Original pin equations in the two projected frames -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open RealizationFamilies.Quotient PolynomialCandidateComparisonFrames PolynomialCandidateIndependent

/-- Cancel both rank-matched frames to read the comparison matrix in the Definition 8.5 pin
equation. -/
private theorem frameGL_matrix {Y : Scheme.{u}} {A B : Y.Modules} {m : ℕ}
    (source : Marked.freeModuleSheaf Y m ≅ A) (target : Marked.freeModuleSheaf Y m ≅ B)
    (G : Matrix.GeneralLinearGroup (Fin m) Γ(Y, ⊤)) :
    freeChartLinearMapMatrixEquiv source target (frameGL source target G).hom = G.val := by
  let basis := (freeSheafAutomorphismMulEquiv Y m).symm G
  rw [freeChartLinearMapMatrixEquiv_apply]
  change freeSheafLinearMapMatrixEquiv Y m m
    (source.hom ≫ (source.symm ≪≫ basis ≪≫ target).hom ≫ target.inv) = G.val
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]
  exact (freeSheafLinearMapMatrix_automorphism Y m basis).trans
    (congrArg Units.val ((freeSheafAutomorphismMulEquiv Y m).apply_symm_apply G))

variable {X : Scheme.{u}} {M N : X.Modules} {l m : ℕ}
    (C : FppfCover.{u,u} X)
    (source : ∀ r : C.I₀, Marked.freeModuleSheaf (C.X r) m ≅
      (Scheme.Modules.pullback (C.f r)).obj M)
    (target : ∀ r : C.I₀, Marked.freeModuleSheaf (C.X r) m ≅
      (Scheme.Modules.pullback (C.f r)).obj N)
    (p : Marked.freeModuleSheaf X l ⟶ M) (q : Marked.freeModuleSheaf X l ⟶ N)

/-- Use the free source pullback isomorphism to retain every column of a Definition 8.5 mark on a
chart. -/
private def pulledPin {A : X.Modules} (p : Marked.freeModuleSheaf X l ⟶ A) (r : C.I₀) :
    Marked.freeModuleSheaf (C.X r) l ⟶ (Scheme.Modules.pullback (C.f r)).obj A :=
  (freeModuleSheafPullbackIso (C.f r) l).inv ≫ (Scheme.Modules.pullback (C.f r)).map p

/-- A fixed or shared mark keeps all of its original columns, while a
retained parameter has one column. Both are pulled through the same
actual common chart and its given source and target frames. -/
def PinMatrixSquare (r : C.I₀) (G : Matrix.GeneralLinearGroup (Fin m) Γ(C.X r, ⊤)) : Prop :=
  G.val * freeChartLinearMapMatrixEquiv (Iso.refl _) (source r) (pulledPin C p r) =
    freeChartLinearMapMatrixEquiv (Iso.refl _) (target r) (pulledPin C q r)

/-- Given the framed restriction of a map, express Definition 8.5 pin preservation by matrix
multiplication. -/
private theorem pulled_pin_iff (r : C.I₀) (h : M ⟶ N)
    (G : Matrix.GeneralLinearGroup (Fin m) Γ(C.X r, ⊤))
    (readout : (Scheme.Modules.pullback (C.f r)).map h = (frameGL (source r) (target r) G).hom) :
    (Scheme.Modules.pullback (C.f r)).map p ≫ (Scheme.Modules.pullback (C.f r)).map h =
      (Scheme.Modules.pullback (C.f r)).map q ↔ PinMatrixSquare C source target p q r G := by
  let F := Scheme.Modules.pullback (C.f r)
  let b := freeModuleSheafPullbackIso (C.f r) l
  have cancel : F.map p ≫ F.map h = F.map q ↔
      pulledPin C p r ≫ F.map h = pulledPin C q r := by
    unfold pulledPin
    simp only [Category.assoc]
    exact (cancel_epi b.inv).symm
  refine cancel.trans ?_
  rw [readout]
  exact (originalComparisonPin_eq_iff_matrix (source r) (target r)
      (frameGL (source r) (target r) G).hom (pulledPin C p r) (pulledPin C q r)).trans
    (by simp only [PinMatrixSquare, frameGL_matrix])

/-- Equality of the original named module pin is reflected by the literal
matrix product on the same common cover used for the whole GL comparison. -/
theorem pin_iff_matrix (hN : IsQuasiCoherentModule N) (h : M ⟶ N)
    (G : ∀ r : C.I₀, Matrix.GeneralLinearGroup (Fin m) Γ(C.X r, ⊤))
    (readout : ∀ r, (Scheme.Modules.pullback (C.f r)).map h =
      (frameGL (source r) (target r) (G r)).hom) :
    p ≫ h = q ↔ ∀ r, PinMatrixSquare C source target p q r (G r) := by
  have reflected := actualCoverMap_eq_iff C (freeModuleSheaf_quasiCoherent X l) hN (p ≫ h) q
  simp only [Functor.map_comp] at reflected
  exact reflected.trans (forall_congr' (fun r => pulled_pin_iff C source target p q r h (G r) (readout r)))

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
