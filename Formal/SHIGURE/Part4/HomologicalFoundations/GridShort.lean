import Formal.SHIGURE.Part4.HomologicalFoundations.GridExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Short exact sequences of total complexes in Appendix C.1 -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K L N : Grid R} (f : K ⟶ L) (g : L ⟶ N)

/-- The coordinatewise composite vanishes on the total complexes. -/
theorem totalMap_zero (he : ∀ i j, Function.Exact (component f i j) (component g i j)) :
    totalMap f ≫ totalMap g = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact DFunLike.ext _ _ (fun x => (onDiagonal_exact f g he n).apply_apply_eq_zero x)

/-- The two total maps, together with the zero composite. -/
def sequence (he : ∀ i j, Function.Exact (component f i j) (component g i j)) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (totalMap f) (totalMap g) (totalMap_zero f g he)

/-- The exactness and both endpoint properties hold in the abelian
category of chain complexes. -/
theorem sequence_shortExact (hf : ∀ i j, Function.Injective (component f i j))
    (he : ∀ i j, Function.Exact (component f i j) (component g i j))
    (hg : ∀ i j, Function.Surjective (component g i j)) :
    (sequence f g he).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact {
    mono_f := (ModuleCat.mono_iff_injective _).mpr (onDiagonal_injective f hf n)
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (onDiagonal_surjective g hg n)
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (onDiagonal_exact f g he n) }

end SHIGURE.Transitivity.Grid
