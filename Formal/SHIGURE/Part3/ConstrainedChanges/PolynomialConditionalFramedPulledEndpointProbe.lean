import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe

/-! # Transport polynomial probes into actual frames after pulling back -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory RealizationFamilies

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : X.Modules} {M' N' : Y.Modules}
  {m n : ℕ} (sourceFrame : Marked.freeModuleSheaf Y m ≅ M')
  (targetFrame : Marked.freeModuleSheaf Y n ≅ N')
  (sourceIso : (Scheme.Modules.pullback g).obj M ≅ M')
  (targetIso : (Scheme.Modules.pullback g).obj N ≅ N')
  (α : M ≅ N)
  {P Q k : Type u} [CommRing k]
  (forward : P → EndpointScalarProbe M N) (reverse : Q → EndpointScalarProbe N M)
  (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)

/-- Evaluate the pulled endpoint in the prescribed transported frames. -/
noncomputable def framedPulledEndpointProbeValue : Γ(Y, ⊤) :=
  framedEndpointPolynomialProbeValue (sourceIso.symm ≪≫ (Scheme.Modules.pullback g).mapIso α ≪≫ targetIso)
    (fun j => ((forward j).pullback g).transport sourceIso targetIso)
    (fun j => ((reverse j).pullback g).transport targetIso sourceIso)
    (g.appTop.hom.comp coeff) p sourceFrame targetFrame

/-- The two matrix directions compute the original polynomial after actual
coefficient restriction. -/
theorem framedPulledEndpointProbeValue_eq_value :
    framedPulledEndpointProbeValue g sourceFrame targetFrame sourceIso targetIso α forward reverse coeff p =
      g.appTop (endpointPolynomialProbeValue α forward reverse coeff p) :=
  (framedEndpointPolynomialProbeValue_eq_value _ _ _ _ _ sourceFrame targetFrame).trans
    ((endpointPolynomialProbeValue_transport ((Scheme.Modules.pullback g).mapIso α)
      (fun j => (forward j).pullback g) (fun j => (reverse j).pullback g)
      (g.appTop.hom.comp coeff) p sourceIso targetIso).trans
        (endpointPolynomialProbeValue_pullback α forward reverse coeff p g))

end SHIGURE.PolynomialRealizations
