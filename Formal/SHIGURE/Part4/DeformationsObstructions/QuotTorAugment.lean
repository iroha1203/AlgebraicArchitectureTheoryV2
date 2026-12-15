import Formal.SHIGURE.Part4.HomologicalFoundations.TorZero
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Augmenting the derived tensor to its classical value (Theorem 12.9)

Implementation notes. Allow any projective resolution and any specified
identification of the ordinary tensor product. On zero-chains the comparison
is the actual tensor of the given augmentation followed by that identification.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] {X M Z : ModuleCat.{u} R}
  (P : ProjectiveResolution X) (e : (tensorLeft X).obj M ≅ Z)

/-- Comparison with the classical tensor product, in homological degrees. -/
def augment : model P M ⟶ (ChainComplex.single₀ _).obj Z :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨(tensor M).map (P.π.f 0) ≫ e.hom, by
    change (tensor M).map (P.complex.d 1 0) ≫ (tensor M).map (P.π.f 0) ≫ e.hom = 0
    rw [← Category.assoc, ← Functor.map_comp, P.complex_d_comp_π_f_zero,
      Functor.map_zero, Limits.zero_comp]⟩

/-- The comparison on zero-chains keeps the chosen augmentation of P. -/
theorem augment_zero : (augment P e).f 0 = (tensor M).map (P.π.f 0) ≫ e.hom := by
  simp only [augment, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

/-- Its induced morphism is precisely the degree-zero isomorphism from C.3
followed by the specified identification of the ordinary tensor. -/
theorem augment_homology :
    homologyMap (augment P e) 0 ≫ (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 Z).hom =
      (zeroIso P M).hom ≫ e.hom := by
  rw [← homologyι_singleObjOpcyclesSelfIso_inv, homologyι_naturality_assoc]
  change _ = ((model P M).homologyι 0 ≫ P.fromLeftDerivedZero' (tensor M)) ≫ e.hom
  rw [Category.assoc]
  apply congrArg ((model P M).homologyι 0 ≫ ·)
  rw [← cancel_epi ((model P M).pOpcycles 0), p_opcyclesMap_assoc,
    P.pOpcycles_comp_fromLeftDerivedZero'_assoc, augment_zero,
    pOpcycles_singleObjOpcyclesSelfIso_inv]
  simp

/-- The comparison always induces an isomorphism in degree zero. -/
theorem augment_at_zero : QuasiIsoAt (augment P e) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := augment_homology P e
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

end SHIGURE.DerivedTensor
