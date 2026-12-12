import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedAffineExtraReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedRecovery

/-! # The full independent affine readout on its actual framed comparison in Definition 8.5 -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedTestData

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} [IsAffine X] (D E : FramedTestData P X)

/-- A framed whole model comparison that commutes with the original mixed
generators and retained parameters identifies the entire raw readout.
This is a comparison of the actual extracted coordinates. -/
theorem readout_eq_of_framed_iso
    (vertex : ∀ v, D.model v ≅ E.model v)
    (frame : ∀ v s, (D.frame v s).hom ≫ (vertex v).hom.onSort s = (E.frame v s).hom)
    (edge : ∀ e s, (D.edge e).onSort s ≫ (vertex e.2.1).hom.onSort ((P.interpretation e).onSort s) =
      (vertex e.1).hom.onSort s ≫ (E.edge e).onSort s)
    (parameter : ∀ p, D.parameter p ≫ (vertex (P.parameterVertex p)).hom.onSort (P.parameterSort p) =
      E.parameter p) :
    D.readout = E.readout := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    have model := SheafPolynomialModel.toChartNaturalModel_eq_of_framed_hom
      (X := X) (S := P.theory v) (m := P.rank v) (A := D.model v) (A' := E.model v) (P.degree v)
      (vertex v).hom (D.frame v) (E.frame v) (frame v)
    have operations := congrArg (fun M : NaturalModel Γ(X, ⊤) (P.theory v) (P.rank v) => M.val) model
    apply congrArg (boundedPrimitivePolynomialEquiv (P.degree v)).symm
    apply Subtype.ext
    exact operations
  · funext e
    have family := freeChartChangeEquiv_eq_of_framed_square
      (X := X) (S := P.theory e.1) (T := P.theory e.2.1) (m := P.rank e.1) (n := P.rank e.2.1)
      (P.degree e.1) (P.degree e.2.1)
      (P.interpretation e) (vertex e.1).hom (vertex e.2.1).hom (D.edge e) (E.edge e)
      (D.frame e.1) (E.frame e.1) (D.frame e.2.1) (E.frame e.2.1)
      (frame e.1) (frame e.2.1) (edge e)
    exact congrArg NaturalLinearStateFamily.matrices family
  · funext p i
    let v := P.parameterVertex p
    let s := P.parameterSort p
    let F := D.frame v s
    let E₀ := E.frame v s
    let a := (vertex v).hom.onSort s
    have inv : F.inv = a ≫ E₀.inv := by
      apply (cancel_epi F.hom).1
      rw [Iso.hom_inv_id, ← Category.assoc, frame v s, Iso.hom_inv_id]
    change freeChartLinearMapMatrixEquiv (Iso.refl _) F (D.parameter p) i 0 =
      freeChartLinearMapMatrixEquiv (Iso.refl _) E₀ (E.parameter p) i 0
    rw [freeChartLinearMapMatrixEquiv_apply, freeChartLinearMapMatrixEquiv_apply, Iso.refl_hom]
    have middle : D.parameter p ≫ F.inv = E.parameter p ≫ E₀.inv := calc
      _ = D.parameter p ≫ a ≫ E₀.inv := congrArg (fun f => D.parameter p ≫ f) inv
      _ = (D.parameter p ≫ a) ≫ E₀.inv := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun f => f ≫ E₀.inv) (parameter p)
    exact congrArg (fun f => freeSheafLinearMapMatrixEquiv X 1 (P.rank v s) f i 0)
      ((CategoryTheory.Category.id_comp (D.parameter p ≫ F.inv)).trans
        (middle.trans (CategoryTheory.Category.id_comp (E.parameter p ≫ E₀.inv)).symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedTestData
