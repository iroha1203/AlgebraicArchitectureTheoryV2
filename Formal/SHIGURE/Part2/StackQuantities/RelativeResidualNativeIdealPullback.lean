import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdeals
import Formal.SHIGURE.Part2.Schemes.SymmetricAlgebraAffinePullback
import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullback

/-! # Native pullback of original affine ideal sources

The ordinary image identities for original affine ideals determine a map from
the full native pulled-back source. Flatness proves that this constructed map
is an isomorphism.

## Implementation notes

The native symmetric-algebra tensor equivalence converts ideal image into the
coefficient span required by affine submodule gluing. The ambient comparison
is the genuine symmetric-algebra pullback, with its unit compatibility proved
by the algebra and module adjunctions. No source comparison is input.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualNativeIdeals
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped TensorProduct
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

include idealImage

/-- API for native ideal source pullback: the ordinary ideal image identity
implies the affine coefficient span, by the native algebra tensor comparison.
The restriction assumptions construct the source submodule data. -/
theorem nativeIdealPullback_baseChange (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    (nativeSubmoduleData E' qc' J naturalJ).submodule V =
      Submodule.span Γ(Y, V.1)
        ((fun x : (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)).val.obj (op U.1) =>
          (SymmetricAlgebraAffinePullback.underlyingModuleIso f E qc τ).hom.val.app (op V.1)
            (affinePullbackSectionsMap f (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E))
              U V inside x)) '' ((nativeSubmoduleData E qc I naturalI).submodule U : Set _)) := by
  let A := SymmetricAlgebraSheaf.algebra E
  let B := SymmetricAlgebraSheaf.algebra E'
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Algebra Γ(X, U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(Y, V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
  have span := ResidualGeometry.idealMap_restrictScalars_eq_span Γ(Y, V.1)
    (nativeIdeal E qc I U) (SymmetricAlgebraAffinePullback.nativeSectionsEquiv f E qc qc' τ U V inside)
    (SymmetricAlgebraAffinePullback.sectionRingHom f E τ U V inside)
    (SymmetricAlgebraAffinePullback.nativeSectionsEquiv_unit f E qc qc' τ U V inside)
  rw [idealImage U V inside] at span
  change (nativeIdeal E' qc' J V).restrictScalars Γ(Y, V.1) = _
  refine span.trans ?_
  congr 1
  apply Set.image_congr
  intro x hx
  exact (SymmetricAlgebraAffinePullback.underlyingModuleIso_sections f E qc τ U V inside x).symm

/-- The actual comparison from the full native pulled-back ideal source.
Its membership proof is derived from the ordinary ideal image equations. -/
def nativeIdealPullbackMap :
    (Scheme.Modules.pullback f).obj (nativeIdealModule E qc I naturalI) ⟶
      nativeIdealModule E' qc' J naturalJ :=
  (nativeSubmoduleData E qc I naturalI).pullbackMap f (nativeSubmoduleData E' qc' J naturalJ)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E' qc')
    (SymmetricAlgebraAffinePullback.underlyingModuleIso f E qc τ)
    (nativeIdealPullback_baseChange f E E' qc qc' τ I J naturalI naturalJ idealImage)

/-- The constructed comparison preserves the original native inclusion square. -/
theorem nativeIdealPullbackMap_inclusion :
    nativeIdealPullbackMap f E E' qc qc' τ I J naturalI naturalJ idealImage ≫
        nativeIdealInclusion E' qc' J naturalJ =
      (Scheme.Modules.pullback f).map (nativeIdealInclusion E qc I naturalI) ≫
        (SymmetricAlgebraAffinePullback.underlyingModuleIso f E qc τ).hom :=
  (nativeSubmoduleData E qc I naturalI).pullbackMap_inclusion f (nativeSubmoduleData E' qc' J naturalJ)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E' qc')
    (SymmetricAlgebraAffinePullback.underlyingModuleIso f E qc τ)
    (nativeIdealPullback_baseChange f E E' qc qc' τ I J naturalI naturalJ idealImage)

/-- Flatness makes the actual native ideal comparison invertible, using
injectivity of the pulled-back original inclusion and the proved span. -/
theorem nativeIdealPullbackMap_isIso [Flat f] :
    IsIso (nativeIdealPullbackMap f E E' qc qc' τ I J naturalI naturalJ idealImage) :=
  (nativeSubmoduleData E qc I naturalI).pullbackMap_isIso f (nativeSubmoduleData E' qc' J naturalJ)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E' qc')
    (SymmetricAlgebraAffinePullback.underlyingModuleIso f E qc τ)
    (nativeIdealPullback_baseChange f E E' qc qc' τ I J naturalI naturalJ idealImage)

/-- The flat native source isomorphism is formed from the already constructed
full-source comparison map. -/
def nativeIdealPullbackIso [Flat f] :
    (Scheme.Modules.pullback f).obj (nativeIdealModule E qc I naturalI) ≅
      nativeIdealModule E' qc' J naturalJ :=
  letI := nativeIdealPullbackMap_isIso f E E' qc qc' τ I J naturalI naturalJ idealImage
  asIso (nativeIdealPullbackMap f E E' qc qc' τ I J naturalI naturalJ idealImage)

/-- The native flat source isomorphism has the original comparison as hom. -/
theorem nativeIdealPullbackIso_hom [Flat f] :
    (nativeIdealPullbackIso f E E' qc qc' τ I J naturalI naturalJ idealImage).hom =
      nativeIdealPullbackMap f E E' qc qc' τ I J naturalI naturalJ idealImage := rfl

end SHIGURE.StackQuantities.ResidualNativeIdeals
