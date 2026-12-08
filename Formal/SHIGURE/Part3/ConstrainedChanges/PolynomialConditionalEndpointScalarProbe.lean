import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ModuleSheafNaturalMaps

/-!
# Scalar probes of actual module-sheaf arrows

## Implementation notes

The seed and linear functional are fixed on the original module sheaves before choosing
a frame. Their contraction is a global section, so a chart reads it by the same pullback
as its other coefficients. Transporting the two maps through a frame preserves the probe
being evaluated.
-/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

/-- An intrinsic probe consists of a section of the input and a linear
functional on the output. Neither carrier needs a free frame. -/
structure EndpointScalarProbe {X : Scheme.{u}} (M N : X.Modules) where
  seed : unitModule X ⟶ M
  readout : N ⟶ unitModule X

namespace EndpointScalarProbe

variable {X Y : Scheme.{u}} {M N M' N' : X.Modules}

/-- Evaluate the actual scalar contraction on the original global section one. -/
def value (probe : EndpointScalarProbe M N) (h : M ⟶ N) : Γ(X, ⊤) :=
  (probe.seed ≫ h ≫ probe.readout).val.app (op ⊤) (1 : Γ(X, ⊤))

/-- Pull back the actual seed and readout with the canonical unit comparison. -/
def pullback (probe : EndpointScalarProbe M N) (f : Y ⟶ X) :
    EndpointScalarProbe ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) where
  seed := (unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map probe.seed
  readout := (Scheme.Modules.pullback f).map probe.readout ≫ (unitModulePullbackIso f).hom

/-- The scalar contraction pulls back by the actual map of global sections,
on arbitrary schemes and without a flatness hypothesis. -/
theorem value_pullback (probe : EndpointScalarProbe M N) (f : Y ⟶ X) (h : M ⟶ N) :
    (probe.pullback f).value ((Scheme.Modules.pullback f).map h) = f.appTop (probe.value h) := by
  let unitComparison := unitModulePullbackIso f
  let contraction := probe.seed ≫ h ≫ probe.readout
  have pulled := unitPointPullback_top f (unitModule X) contraction
  have mate := unitModulePullbackIso_homEquiv f
  rw [Adjunction.homEquiv_apply] at mate
  have coefficient := congrArg (fun k => k.val.app (op ⊤) (probe.value h)) mate
  change unitComparison.hom.val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (unitModule X)).val.app
      (op ⊤) (probe.value h)) = f.appTop (probe.value h) at coefficient
  have combined := (congrArg (unitComparison.hom.val.app (op ⊤)) pulled).trans coefficient
  change (unitComparison.inv ≫ (Scheme.Modules.pullback f).map contraction ≫ unitComparison.hom).val.app
    (op ⊤) (1 : Γ(Y, ⊤)) = f.appTop (probe.value h) at combined
  simpa only [contraction, unitComparison, EndpointScalarProbe.value, EndpointScalarProbe.pullback,
    CategoryTheory.Functor.map_comp, Category.assoc] using combined

/-- Transport the same probe along two actual isomorphisms of its carriers. -/
def transport (probe : EndpointScalarProbe M N) (source : M ≅ M') (target : N ≅ N') :
    EndpointScalarProbe M' N' where
  seed := probe.seed ≫ source.hom
  readout := target.inv ≫ probe.readout

/-- The transported seed and readout cancel the coordinate changes of the arrow. -/
theorem value_transport (probe : EndpointScalarProbe M N)
    (source : M ≅ M') (target : N ≅ N') (h : M ⟶ N) :
    (probe.transport source target).value (source.inv ≫ h ≫ target.hom) = probe.value h := by
  simp only [EndpointScalarProbe.value, EndpointScalarProbe.transport, Category.assoc,
    Iso.hom_inv_id_assoc, Category.id_comp]

end EndpointScalarProbe
end SHIGURE.PolynomialRealizations
