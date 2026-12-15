import Formal.SHIGURE.Part4.HomologicalFoundations.GridMap

/-! # Exactness on the diagonals of a first quadrant double complex (C.1) -/

namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K L N : Grid R} (f : K ⟶ L) (g : L ⟶ N)

/-- A componentwise injection stays injective on a diagonal. -/
theorem onDiagonal_injective (hf : ∀ i j, Function.Injective (component f i j)) (n : ℕ) :
    Function.Injective (onDiagonal f n) := by
  intro x y e
  apply Subtype.ext
  funext i j
  exact hf i j (congrArg (fun z : L.diagonal n => z.val i j) e)

/-- Lift only the on-diagonal components. This works even for a map
which is not surjective away from the given element. -/
theorem diagonal_lift (n : ℕ) (y : L.diagonal n)
    (hy : ∀ i j, i+j = n → ∃ x, component f i j x = y.val i j) :
    ∃ x, onDiagonal f n x = y := by
  classical
  let x := fun i j => if e : i+j = n then (hy i j e).choose else 0
  refine ⟨⟨x, fun i j h => dif_neg h⟩, ?_⟩
  apply Subtype.ext
  funext i j
  change component f i j (x i j) = y.val i j
  by_cases e : i+j = n
  · rw [show x i j = _ from dif_pos e]
    exact (hy i j e).choose_spec
  · rw [show x i j = 0 from dif_neg e, map_zero, y.property i j e]

/-- A componentwise surjection stays surjective on a diagonal. -/
theorem onDiagonal_surjective (hg : ∀ i j, Function.Surjective (component g i j)) (n : ℕ) :
    Function.Surjective (onDiagonal g n) :=
  fun y => diagonal_lift g n y (fun i j _ => hg i j _)

/-- Exactness at the middle diagonal follows by lifting the kernel
coordinates and by checking the composite coordinatewise. -/
theorem onDiagonal_exact
    (he : ∀ i j, Function.Exact (component f i j) (component g i j)) (n : ℕ) :
    Function.Exact (onDiagonal f n) (onDiagonal g n) := by
  intro y
  constructor
  · intro h
    refine diagonal_lift f n y (fun i j _ => (he i j _).mp ?_)
    exact congrArg (fun z : N.diagonal n => z.val i j) h
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    funext i j
    exact (he i j).apply_apply_eq_zero _

end SHIGURE.Transitivity.Grid
