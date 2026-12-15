import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulBottom
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The Koszul augmentation and its degree-zero homology (Lemma C.3)

Implementation notes. The degree-zero quotient map induces a map of complexes
to the quotient concentrated in degree zero. Its exactness and surjectivity
identify the induced map on homology for arbitrary sequences.
-/

noncomputable section
namespace SHIGURE.Koszul
open CategoryTheory
open scoped Pointwise

universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (rs : List R)

/-- The canonical augmentation of the Koszul complex in Lemma C.3. -/
def augmentation : (koszul M rs).complex ⟶
    (ChainComplex.single₀ _).obj (ModuleCat.of R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M))) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom ((Ideal.ofList rs • ⊤ : Submodule R M).mkQ.comp
      (koszul M rs).bottom.toLinearMap), by
      rw [(koszul M rs).complex_d 0]
      exact ModuleCat.hom_ext (bottom_exact M rs).linearMap_comp_eq_zero⟩

/-- In degree zero the augmentation is the quotient in the chosen coordinates. -/
@[simp]
theorem augmentation_f_zero : (augmentation M rs).f 0 =
    ModuleCat.ofHom ((Ideal.ofList rs • ⊤ : Submodule R M).mkQ.comp
      (koszul M rs).bottom.toLinearMap) := by
  simp only [augmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

/-- The augmentation induces an isomorphism in degree zero for every sequence. -/
theorem augmentation_zero : QuasiIsoAt (augmentation M rs) 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact, ModuleCat.epi_iff_surjective]
    dsimp only [HomologicalComplex.shortComplexFunctor']
    rw [(koszul M rs).complex_d 0, augmentation_f_zero]
    exact ⟨bottom_exact M rs, (Ideal.ofList rs • ⊤ : Submodule R M).mkQ_surjective.comp
      (koszul M rs).bottom.surjective⟩
  all_goals rfl

/-- The degree-zero isomorphism of Lemma C.3 induced by the augmentation. -/
def homologyZero : (koszul M rs).complex.homology 0 ≅
    ModuleCat.of R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) := by
  letI := augmentation_zero M rs
  exact isoOfQuasiIsoAt (augmentation M rs) 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _

end SHIGURE.Koszul
