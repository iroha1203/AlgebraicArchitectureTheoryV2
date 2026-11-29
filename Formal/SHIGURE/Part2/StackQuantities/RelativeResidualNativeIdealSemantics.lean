import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdeals
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Vanishing of the actual native residual ideal inclusion

The original affine ideal family and its ring-restriction equations construct
the source sheaf and its affine comparisons. For any actual algebra map, the
constructed inclusion vanishes precisely when that map kills each original
coefficient ideal. No quasi-coherence of the target algebra is required.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualNativeIdeals
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
universe u

/-- Vanishing of a module map can be checked on the affine basis, even when
its target is an arbitrary module sheaf. -/
private theorem moduleHom_eq_zero_iff_affine {X : Scheme.{u}} {M N : X.Modules}
    (m : M ⟶ N) :
    m = 0 ↔ ∀ (U : X.affineOpens) (x : M.val.obj (op U.1)),
      m.val.app (op U.1) x = 0 := by
  constructor
  · rintro rfl U x
    rfl
  · intro h
    apply (Scheme.Modules.toPresheaf X).map_injective
    have hb : TopologicalSpace.Opens.IsBasis
        (Set.range (fun U : X.affineOpens => U.1)) := by
      simpa only [Subtype.range_coe_subtype] using X.isBasis_affineOpens
    apply TopCat.Sheaf.hom_ext M.presheaf ⟨N.presheaf, N.isSheaf⟩ hb
    intro U
    ext x
    exact h U x

/-- Evaluation of module composition is proved before concrete glued
source sheaves are substituted. -/
private theorem moduleHom_comp_app {X : Scheme.{u}} {M N P : X.Modules}
    (m : M ⟶ N) (n : N ⟶ P) (U : X.Opens) (x : M.val.obj (op U)) :
    (m ≫ n).val.app (op U) x = n.val.app (op U) (m.val.app (op U) x) := rfl

variable {X : Scheme.{u}} (E : X.Modules) (qc : IsQuasiCoherentModule E)
  (I : ∀ U : X.affineOpens, Ideal (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))))
  (natural : ∀ (U V : X.affineOpens) (inside : V.1 ≤ U.1),
    (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V)

/-- The actual included affine source section is evaluated by the original
algebra map on the actual symmetric-algebra section comparison. -/
theorem nativeIdealInclusion_comp_affine (C : Under X.sheaf)
    (g : SymmetricAlgebraSheaf.algebra E ⟶ C) (U : X.affineOpens) (x : I U) :
    letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
      ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
    (nativeIdealInclusion E qc I natural ≫ (algebraUnderlyingFunctor X).map g).val.app
        (op U.1) (nativeIdealAffineEquiv E qc I natural U x) =
      ((g.right.val.app (op U.1)).hom.comp
        (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom) x := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  rw [moduleHom_comp_app, nativeIdealAffineEquiv_inclusion]
  exact algebraUnderlyingFunctor_map_app (A := SymmetricAlgebraSheaf.algebra E)
    (C := C) g U.1 (SymmetricAlgebraSheaf.affineSectionIso E qc U x)

/-- The genuinely constructed native ideal inclusion is killed exactly when
the actual algebra map kills every original affine coefficient ideal. The
source, inclusion, and affine section equivalences are all constructed from
the original ideal family and its ordinary ring-restriction equations. -/
theorem nativeIdealInclusion_comp_eq_zero_iff (C : Under X.sheaf)
    (g : SymmetricAlgebraSheaf.algebra E ⟶ C) :
    nativeIdealInclusion E qc I natural ≫ (algebraUnderlyingFunctor X).map g = 0 ↔
      ∀ U : X.affineOpens,
        letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
          ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
        I U ≤ RingHom.ker
        ((g.right.val.app (op U.1)).hom.comp
          (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom) := by
  constructor
  · intro h U x hx
    letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
      ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
    have hz := (moduleHom_eq_zero_iff_affine
      (nativeIdealInclusion E qc I natural ≫ (algebraUnderlyingFunctor X).map g)).mp h
        U (nativeIdealAffineEquiv E qc I natural U ⟨x, hx⟩)
    exact (nativeIdealInclusion_comp_affine E qc I natural C g U ⟨x, hx⟩).symm.trans hz
  · intro h
    apply (moduleHom_eq_zero_iff_affine
      (nativeIdealInclusion E qc I natural ≫ (algebraUnderlyingFunctor X).map g)).mpr
    intro U y
    letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
      ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
    obtain ⟨x, rfl⟩ := (nativeIdealAffineEquiv E qc I natural U).surjective y
    exact (nativeIdealInclusion_comp_affine E qc I natural C g U x).trans
      (h U x.property)

end SHIGURE.StackQuantities.ResidualNativeIdeals
