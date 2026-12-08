import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointPositive

/-! # A nonconstant forward-and-inverse probe on the original signed nonlinear example -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent SemanticChanges RealizationFamilies
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Identify the original member's state line with the unit sheaf by the native pullback comparison. -/
private noncomputable def memberStateUnit (r : Fin 2) :
    (localUnframed r).str.carrier SortName.state ≅ unitModule (localCover.X r) :=
  unitModulePullbackIso (localCover.f r)

/-- The original rank-one state probe uses the native pullback unit. -/
noncomputable def twoThreeOriginalMemberStateProbe (r : Fin 2) :
    EndpointScalarProbe ((localUnframed r).str.carrier SortName.state)
      ((localUnframed r).str.carrier SortName.state) where
  seed := (memberStateUnit r).inv
  readout := (memberStateUnit r).hom

/-- The authored polynomial uses the forward coordinate and the inverse coordinate. -/
def twoThreeEndpointProbePolynomial : MvPolynomial (Unit ⊕ Unit) ℤ :=
  MvPolynomial.X (.inl ()) + MvPolynomial.X (.inr ())

/-- Evaluate the two actual endpoint arrows at the original unit seed on a cover member. -/
noncomputable def twoThreeOriginalMemberProbeValue (r : Fin 2) : Γ(localCover.X r, ⊤) :=
  endpointPolynomialProbeValue ((originalFixedEndpoint r).onSort SortName.state)
    (fun _ : Unit => twoThreeOriginalMemberStateProbe r) (fun _ : Unit => twoThreeOriginalMemberStateProbe r)
    (Int.castRingHom (Γ(localCover.X r, ⊤))) twoThreeEndpointProbePolynomial

/-- The unit seed and functional read one from the identity state map. -/
private theorem originalMemberStateProbe_identity (r : Fin 2) : (twoThreeOriginalMemberStateProbe r).value (𝟙 _) = 1 := by
  change ((memberStateUnit r).inv ≫ 𝟙 _ ≫ (memberStateUnit r).hom).val.app (op ⊤) (1 : Γ(localCover.X r, ⊤)) = _
  rw [Category.id_comp, Iso.inv_hom_id]
  rfl

/-- The same probe reads minus one from the negative state map. -/
private theorem originalMemberStateProbe_negative (r : Fin 2) : (twoThreeOriginalMemberStateProbe r).value (-𝟙 _) = -1 := by
  change ((memberStateUnit r).inv ≫ (-𝟙 _) ≫ (memberStateUnit r).hom).val.app (op ⊤)
    (1 : Γ(localCover.X r, ⊤)) = _
  rw [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- The original endpoint comparison is the identity on the state carrier over D(2). -/
private theorem originalFixedEndpoint_two_state :
    (originalFixedEndpoint 0).onSort SortName.state = Iso.refl _ := by
  apply Iso.ext
  change (localFrame 0 SortName.state).inv = 𝟙 _
  rw [localFrame_two, Iso.refl_inv]

/-- Both probes read +1 on D(2) and −1 on D(3), giving distinct signed formulas. -/
theorem twoThreeOriginalMemberProbe_values :
    twoThreeOriginalMemberProbeValue 0 = 1 + 1 ∧ twoThreeOriginalMemberProbeValue 1 = -1 + -1 := by
  constructor
  · unfold twoThreeOriginalMemberProbeValue endpointPolynomialProbeValue
    rw [originalFixedEndpoint_two_state]
    simp only [twoThreeEndpointProbePolynomial, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
      endpointScalarProbeValues_forward, endpointScalarProbeValues_reverse,
      Iso.refl_hom, Iso.refl_inv]
    exact congrArg₂ (· + ·) (originalMemberStateProbe_identity 0) (originalMemberStateProbe_identity 0)
  · unfold twoThreeOriginalMemberProbeValue endpointPolynomialProbeValue
    rw [originalFixedEndpoint_three_state]
    simp only [twoThreeEndpointProbePolynomial, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
      endpointScalarProbeValues_forward, endpointScalarProbeValues_reverse,
      Iso.symm_hom, Iso.symm_inv, negativeIdentityIso, originalMemberStateProbe_negative]

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
