import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinPullback

/-! # Base change of the labelled matrix action

## Implementation notes

Pull the free source and the comparison on its target at once.
The canonical free comparison converts the action to the image
of the same GL under the map on global sections.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges RealizationFamilies.Quotient PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y : Scheme.{u}} {n : ℕ} {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : Y ⟶ X)

local notation "L" => Marked.freeModuleSheaf X n

/-- The matrix action in Theorem 8.6 is equivariant for the
actual change of coefficients even over nonaffine test schemes. -/
theorem pullbackPoint_frameAction (p : Points L A)
    (G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    pullbackPoint f n (frameAction p G) =
      frameAction (pullbackPoint f n p) (Matrix.GeneralLinearGroup.map f.appTop.hom G) := by
  let eX := freeSheafAutomorphismMulEquiv X n
  let eY := freeSheafAutomorphismMulEquiv Y n
  let g : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤) →*
      Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤) := Matrix.GeneralLinearGroup.map f.appTop.hom
  have eqn : freeSheafAutomorphismPullback f n (eX.symm G) = eY.symm (g G) := by
    apply eY.injective
    exact (freeSheafAutomorphismEquiv_natural f n (eX.symm G)).trans
      ((congrArg g (eX.apply_symm_apply G)).trans (eY.apply_symm_apply (g G)).symm)
  change (⟨p.1, pullFreeColumn f ((eX.symm G).hom ≫ p.2)⟩ :
    Points (Marked.freeModuleSheaf Y n) ((nativePolynomialPullback f).obj A)) =
      ⟨p.1, (eY.symm (g G)).hom ≫ pullFreeColumn f p.2⟩
  rw [← eqn]
  simp only [pullFreeColumn, freeSheafAutomorphismPullback, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- A comparison acting by a matrix in two given frames in Theorem
8.6 acts by the entrywise image in their pulled frames. -/
theorem pullback_frameEquation (h : A ⟶ B) (p : Points L A) (t : Points L B)
    (G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤))
    (eqn : map L h p = frameAction t G) :
    map (Marked.freeModuleSheaf Y n) ((nativePolynomialPullback f).map h) (pullbackPoint f n p) =
      frameAction (pullbackPoint f n t) (Matrix.GeneralLinearGroup.map f.appTop.hom G) := by
  rw [← pullbackPoint_map, eqn, pullbackPoint_frameAction]

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
