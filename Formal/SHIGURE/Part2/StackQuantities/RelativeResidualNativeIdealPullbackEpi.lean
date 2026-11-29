import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdealPullback
import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullbackEpi

/-! # Epimorphisms of native full ideal pullback sources

The ordinary affine ideal-image equations make the native full-source
comparison an epimorphism for arbitrary scheme morphisms. The domain remains
the original pulled-back ideal module.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualNativeIdeals
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (E' : Y.Modules)
  (qc : IsQuasiCoherentModule E) (qc' : IsQuasiCoherentModule E')
  (τ : (Scheme.Modules.pullback f).obj E ≅ E')
  (I : ∀ U : X.affineOpens, Ideal (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))))
  (J : ∀ V : Y.affineOpens, Ideal (SymmetricAlgebra Γ(Y, V.1) (E'.val.obj (op V.1))))
  (naturalI : ∀ (U V : X.affineOpens) (inside : V.1 ≤ U.1),
    (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V)
  (naturalJ : ∀ (U V : Y.affineOpens) (inside : V.1 ≤ U.1),
    (J U).map ((SymmetricAlgebraSheaf.presheaf E').map (homOfLE inside).op).hom = J V)
  (idealImage : ∀ (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1),
    (nativeIdeal E qc I U).map (SymmetricAlgebraAffinePullback.sectionRingHom f E τ U V inside) =
      nativeIdeal E' qc' J V)

/-- Ordinary affine ideal-image identities prove that the original native
pullback comparison is an epimorphism, retaining its full source for nonflat
maps. Its coefficient span is derived from the native algebra comparison. -/
theorem nativeIdealPullbackMap_epi :
    Epi (nativeIdealPullbackMap f E E' qc qc' τ I J naturalI naturalJ idealImage) :=
  (nativeSubmoduleData E qc I naturalI).pullbackMap_epi f (nativeSubmoduleData E' qc' J naturalJ)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E' qc')
    (SymmetricAlgebraAffinePullback.underlyingModuleIso f E qc τ)
    (nativeIdealPullback_baseChange f E E' qc qc' τ I J naturalI naturalJ idealImage)

end SHIGURE.StackQuantities.ResidualNativeIdeals
