import Formal.SHIGURE.Part4.HomologicalFoundations.GridSingle

/-! # The edge map from a first quadrant total complex (C.1)

## Implementation notes

Use an ordinary chain map from the bottom row to the target complex.
The single extra compatibility needed to project from the total complex
is that this map kills vertical boundaries. Column exactness is used only
later, to show this projection is a quasi-isomorphism.
-/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K : Grid R} {C : ChainComplex (ModuleCat.{u} R) ℕ}
  (a : ∀ i, K.cell i 0 →ₗ[R] C.X i)
  (ha : ∀ i x, a i (K.h i 0 x) = (C.d (i+1) i) (a (i+1) x))
  (hv : ∀ i x, a i (K.v i 0 x) = 0)

/-- Read the coordinate on the horizontal axis and apply the augmentation. -/
def edge (n : ℕ) : K.diagonal n →ₗ[R] C.X n where
  toFun x := a n (x.val n 0)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

/-- The horizontal boundary agrees with the target differential. The term
coming from vertical degree one is sent to zero. -/
theorem edge_d (ha : ∀ i x, a i (K.h i 0 x) = (C.d (i+1) i) (a (i+1) x))
    (hv : ∀ i x, a i (K.v i 0 x) = 0) (n : ℕ) (x : K.diagonal (n+1)) :
    C.d (n+1) n (edge a (n+1) x) = edge a n (K.differential n x) := by
  change C.d (n+1) n (a (n+1) _) = a n ((K.differential n x).val n 0)
  rw [differential_apply, map_add, map_smul, ha, hv, smul_zero, add_zero]

/-- The augmentation of a double complex induces a chain map. -/
def augment (ha : ∀ i x, a i (K.h i 0 x) = (C.d (i+1) i) (a (i+1) x))
    (hv : ∀ i x, a i (K.v i 0 x) = 0) : K.total ⟶ C where
  f n := ModuleCat.ofHom (edge a n)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [total_d]
    exact ModuleCat.hom_ext (DFunLike.ext _ _ (edge_d a ha hv j))

/-- The edge map is surjective in every degree when the augmentations are. -/
theorem edge_surjective (hs : ∀ i, Function.Surjective (a i)) (n : ℕ) :
    Function.Surjective (edge a n) := by
  intro y
  obtain ⟨x, hx⟩ := hs n y
  refine ⟨K.single (Nat.add_zero n) x, ?_⟩
  exact (congrArg (a n) (single_same K _ x)).trans hx

end SHIGURE.Transitivity.Grid
