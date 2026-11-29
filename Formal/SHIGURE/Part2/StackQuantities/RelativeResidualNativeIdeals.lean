import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeComparisons
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualIdealSpans
import Formal.SHIGURE.Part2.Schemes.AffineSubmoduleGluing

/-! # Actual native source sheaves from original affine ideals

Only ideals on one original scheme and their ordinary ring-restriction
identities are input. The source sheaf, its inclusion, quasi-coherence,
and original affine coefficient comparisons are constructed below.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualNativeIdeals
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open ResidualNativeComparisons ResidualGeometry
open scoped TensorProduct Classical
universe u

variable {X : Scheme.{u}} (E : X.Modules) (qc : IsQuasiCoherentModule E)
  (I : ∀ U : X.affineOpens, Ideal (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))))

/-- Read the original coefficient ideal in the actual algebra sections. -/
def nativeIdeal (U : X.affineOpens) :
    Ideal ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  exact (I U).map (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom

/-- The same original ideal as a submodule of the native algebra module. -/
def nativeSubmodule (U : X.affineOpens) :
    Submodule Γ(X, U.1) ((algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)).val.obj (op U.1)) := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  exact (nativeIdeal E qc I U).restrictScalars Γ(X, U.1)

variable (natural : ∀ (U V : X.affineOpens) (inside : V.1 ≤ U.1),
  (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V)

/-- The native ideal restriction is derived from the original affine
ideal restriction and the actual algebra-section comparison. -/
theorem nativeIdeal_restriction
    (natural : ∀ (U V : X.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V) (U V : X.affineOpens) (inside : V.1 ≤ U.1) :
    (nativeIdeal E qc I U).map
        ((SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op).hom =
      nativeIdeal E qc I V := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(X, V.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op V.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op V.1)).hom.toAlgebra
  have h : ((SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op).hom.comp
      (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom =
      (SymmetricAlgebraSheaf.affineSectionIso E qc V).toRingHom.comp
        ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom := by
    apply RingHom.ext
    intro x
    exact affineSectionIso_restrict E qc U V inside x
  unfold nativeIdeal
  rw [Ideal.map_map, h, ← Ideal.map_map, natural U V inside]

/-- Original affine ideals supply the actual submodule gluing data.
The principal span identity is proved from the actual tensor comparison. -/
def nativeSubmoduleData
    (natural : ∀ (U V : X.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V) : AffineSubmoduleData (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)) where
  submodule := nativeSubmodule E qc I
  restriction U V inside x hx := by
    change x ∈ nativeIdeal E qc I U at hx
    change (SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op x ∈
      nativeIdeal E qc I V
    rw [← nativeIdeal_restriction E qc I natural U V inside]
    exact Ideal.mem_map_of_mem _ hx
  principal U r := by
    let V := X.affineBasicOpen r
    let C := SymmetricAlgebraSheaf.algebra E
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    letI : Algebra Γ(X, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(X, V.1) (C.right.val.obj (op V.1)) := (C.hom.val.app (op V.1)).hom.toAlgebra
    change Submodule.span Γ(X, V.1)
        ((fun x : C.right.val.obj (op U.1) =>
          (show C.right.val.obj (op V.1) from C.right.val.map (homOfLE (X.basicOpen_le r)).op x)) ''
          (nativeIdeal E qc I U : Set _)) = (nativeIdeal E qc I V).restrictScalars Γ(X, V.1)
    have hs := idealMap_restrictScalars_eq_span Γ(X, V.1) (nativeIdeal E qc I U)
      (nativeAffineRestrictionIso E qc U V (X.basicOpen_le r))
      (C.right.val.map (homOfLE (X.basicOpen_le r)).op).hom
      (nativeAffineRestrictionIso_unit E qc U V (X.basicOpen_le r))
    exact hs.symm.trans (congrArg
      (fun J : Ideal (C.right.val.obj (op V.1)) => J.restrictScalars Γ(X, V.1))
      (nativeIdeal_restriction E qc I natural U V (X.basicOpen_le r)))

/-- The actual residual source module on the original scheme. -/
def nativeIdealModule : X.Modules :=
  (nativeSubmoduleData E qc I natural).module (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)

/-- The module glued from the given restriction-compatible affine ideals
is quasi-coherent. -/
theorem nativeIdealModule_quasiCoherent : IsQuasiCoherentModule (nativeIdealModule E qc I natural) :=
  (nativeSubmoduleData E qc I natural).quasiCoherent (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)

/-- The glued ideal module maps into the underlying symmetric-algebra
module by the inclusions of its native affine submodules. -/
def nativeIdealInclusion : nativeIdealModule E qc I natural ⟶
    algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E) :=
  (nativeSubmoduleData E qc I natural).inclusion (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)

/-- The morphism from the glued ideal module into the ambient algebra
module is monic, as follows from the affine submodule inclusions. -/
instance nativeIdealInclusion_mono : Mono (nativeIdealInclusion E qc I natural) :=
  (nativeSubmoduleData E qc I natural).inclusion_mono (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)

/-- The original affine ideal and its native-coordinate image are the
same coefficient module, through the actual algebra-section isomorphism. -/
def nativeIdealLinearEquiv (U : X.affineOpens) :
    (I U) ≃ₗ[Γ(X, U.1)] nativeSubmodule E qc I U := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  let e := SymmetricAlgebraSheaf.affineSectionIso E qc U
  have he : ((I U).restrictScalars Γ(X, U.1)).map e.toLinearMap =
      (nativeIdeal E qc I U).restrictScalars Γ(X, U.1) := by
    ext x
    exact (Ideal.mem_map_of_equiv e.toRingEquiv x).symm
  exact (e.toLinearEquiv.submoduleMap ((I U).restrictScalars Γ(X, U.1))).trans
    (LinearEquiv.ofEq _ _ he)

/-- Forgetting membership after the ideal coefficient comparison gives
the affine algebra-section image of the original ideal element. -/
theorem nativeIdealLinearEquiv_coe (U : X.affineOpens) (x : I U) :
    ((nativeIdealLinearEquiv E qc I U x : nativeSubmodule E qc I U) :
      (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)).val.obj (op U.1)) =
      SymmetricAlgebraSheaf.affineSectionIso E qc U x := by
  rfl

/-- Original coefficient elements give exactly the actual affine source
sections. The inverse is the genuine affine recovery of the glued sheaf. -/
def nativeIdealAffineEquiv (U : X.affineOpens) :
    (I U) ≃ₗ[Γ(X, U.1)] (nativeIdealModule E qc I natural).val.obj (op U.1) :=
  (nativeIdealLinearEquiv E qc I U).trans
    ((nativeSubmoduleData E qc I natural).affineSectionsIso
      (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc) U).toLinearEquiv.symm

/-- Including a source section recovered from an affine ideal element
gives that element under the affine algebra-section comparison. -/
theorem nativeIdealAffineEquiv_inclusion (U : X.affineOpens) (x : I U) :
    (nativeIdealInclusion E qc I natural).val.app (op U.1)
        (nativeIdealAffineEquiv E qc I natural U x) =
      SymmetricAlgebraSheaf.affineSectionIso E qc U x := by
  have h := congrArg (fun f => f (nativeIdealLinearEquiv E qc I U x))
    ((nativeSubmoduleData E qc I natural).affineSectionsIso_inclusion
      (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc) U)
  exact h.trans (nativeIdealLinearEquiv_coe E qc I U x)

/-- Equality of the original affine ideal family gives the canonical
source isomorphism; no descended source comparison is supplied. -/
def nativeIdealModuleIsoOfEq
    (J : ∀ U : X.affineOpens, Ideal (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))))
    (naturalJ : ∀ (U V : X.affineOpens) (inside : V.1 ≤ U.1),
      (J U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = J V)
    (same : I = J) : nativeIdealModule E qc I natural ≅ nativeIdealModule E qc J naturalJ :=
  eqToIso (by cases same; rfl)

/-- The source isomorphism induced by equality of the affine ideal families
commutes with their inclusions into the same ambient algebra module. -/
theorem nativeIdealModuleIsoOfEq_inclusion
    (J : ∀ U : X.affineOpens, Ideal (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))))
    (naturalJ : ∀ (U V : X.affineOpens) (inside : V.1 ≤ U.1),
      (J U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = J V)
    (same : I = J) :
    (nativeIdealModuleIsoOfEq E qc I natural J naturalJ same).hom ≫
        nativeIdealInclusion E qc J naturalJ = nativeIdealInclusion E qc I natural := by
  cases same
  exact Category.id_comp _

end SHIGURE.StackQuantities.ResidualNativeIdeals
