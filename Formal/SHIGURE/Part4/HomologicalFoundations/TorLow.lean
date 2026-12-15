import Formal.SHIGURE.Part4.HomologicalFoundations.TorExact
import Formal.SHIGURE.Part4.HomologicalFoundations.TorZero

/-!
# The low-degree boundary with ordinary tensor target (Appendices C.3, C.8)

Implementation notes. Fix the free resolution by elements for the boundary.
The augmentation in degree zero takes the boundary into the ordinary tensor
product. Both squares in Proposition C.10 then use the actual coefficient maps.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] (X : ModuleCat.{u} R)
  {S T : ShortComplex (ModuleCat.{u} R)}

/-- C.3, the degree-zero Tor comparison with ordinary tensor. -/
def torZeroIso (M : ModuleCat.{u} R) : tor X M 0 ≅ (tensorLeft X).obj M :=
  torIso (resolution X) M 0 ≪≫ zeroIso (resolution X) M

/-- Naturality in the coefficient module at the end of the Tor sequence. -/
theorem torZeroIso_natural {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    torMap X f 0 ≫ (torZeroIso X N).hom =
      (torZeroIso X M).hom ≫ (tensorLeft X).map f := by
  rw [torZeroIso, torZeroIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, torMap,
    torIso_natural, Category.assoc, zeroIso_natural, Category.assoc]

/-- C.10, the connecting map out of Tor in degree one. -/
def connecting (h : S.ShortExact) : tor X S.X₃ 1 ⟶ (tensorLeft X).obj S.X₁ :=
  delta (resolution X) h 0 ≫ (torZeroIso X S.X₁).hom

/-- C.10, the connecting map written directly on the complex of the free resolution. -/
theorem connecting_eq (h : S.ShortExact) :
    connecting X h = (torIso (resolution X) S.X₃ 1).hom ≫
      boundary (resolution X) h 0 ≫ (zeroIso (resolution X) S.X₁).hom := by
  rw [connecting, torZeroIso, Iso.trans_hom, ← Category.assoc, delta_hom, Category.assoc]

/-- C.10, exactness at Tor in degree one. -/
theorem exact_to_connecting (h : S.ShortExact) :
    Function.Exact (torMap X S.g 1).hom (connecting X h).hom := by
  intro x
  change (torZeroIso X S.X₁).hom.hom ((delta (resolution X) h 0).hom x) = 0 ↔ _
  rw [map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).mp inferInstance)]
  exact exact_before (resolution X) h 0 x

/-- C.10, exactness at the tensor product of the first coefficient module. -/
theorem exact_connecting (h : S.ShortExact) :
    Function.Exact (connecting X h).hom ((tensorLeft X).map S.f).hom := by
  apply transfer ((sequence_exact (resolution X) h).homology_exact₁ 1 0 (by simp)) _ _
    (torIso (resolution X) S.X₃ 1) (zeroIso (resolution X) S.X₁).symm
    (zeroIso (resolution X) S.X₂).symm
  · rw [connecting_eq, Iso.symm_hom, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  · rw [← cancel_mono (zeroIso (resolution X) S.X₂).hom, Category.assoc, Category.assoc]
    change (zeroIso (resolution X) S.X₁).inv ≫ homologyMap (modelMap (resolution X) S.f) 0 ≫
      (zeroIso (resolution X) S.X₂).hom = (tensorLeft X).map S.f ≫
      (zeroIso (resolution X) S.X₂).inv ≫ (zeroIso (resolution X) S.X₂).hom
    rw [zeroIso_natural, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Naturality of the connecting map for the morphisms in C.10. -/
theorem connecting_natural (f : S ⟶ T) (h : S.ShortExact) (h' : T.ShortExact) :
    connecting X h ≫ (tensorLeft X).map f.τ₁ =
      torMap X f.τ₃ 1 ≫ connecting X h' := by
  rw [connecting, connecting, Category.assoc, ← torZeroIso_natural, ← Category.assoc,
    delta_natural, Category.assoc]

/-- A flat first argument preserves the injection, so the image in C.10 vanishes. -/
theorem connecting_eq_zero_of_flat {R : Type u} [CommRing R] (X : ModuleCat.{u} R)
    [Module.Flat R X] {S : ShortComplex (ModuleCat.{u} R)} (h : S.ShortExact) :
    connecting X h = 0 := by
  have hi : Function.Injective ((tensorLeft X).map S.f).hom :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := X) S.f.hom h.moduleCat_injective_f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (connecting X h).hom x = 0
  apply hi
  rw [map_zero]
  exact (exact_connecting X h).apply_apply_eq_zero x

/-- Right endpoint of the long exact sequence in C.3. -/
theorem torZero_surjective (h : S.ShortExact) : Function.Surjective (torMap X S.g 0).hom := by
  have hs : Function.Surjective ((tensorLeft X).map S.g).hom :=
    LinearMap.lTensor_surjective X ((ModuleCat.epi_iff_surjective S.g).mp h.epi_g)
  intro y
  obtain ⟨z, hz⟩ := hs ((torZeroIso X S.X₃).hom.hom y)
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (torZeroIso X S.X₂).hom).mp inferInstance z
  refine ⟨x, ?_⟩
  apply (ModuleCat.mono_iff_injective (torZeroIso X S.X₃).hom).mp inferInstance
  change (torMap X S.g 0 ≫ (torZeroIso X S.X₃).hom).hom x = _
  rw [torZeroIso_natural, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (congrArg ((tensorLeft X).map S.g).hom hx).trans hz

end SHIGURE.DerivedTensor
