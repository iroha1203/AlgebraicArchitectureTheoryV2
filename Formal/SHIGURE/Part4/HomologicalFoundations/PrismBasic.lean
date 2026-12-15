import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleMap

/-!
# Face homotopies for the labels of relative forms (C.1)

## Implementation notes

The maps on labels are maps of sets. We need only the face relations
that cancel in the alternating sum on free modules. An individual prism
has two ends, common internal faces, and two kinds of exterior faces.
We allow a sequence of prisms because identifying variables can merge
coefficients, whereas the extra degeneracy on coefficients is nonlinear.

Degree n here is the ordinary simplicial degree, with n + 1 vertices.
Use natural indices and ask for equations only on the indicated ranges.
-/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

/-- One prism between two families of endomorphisms. The face with index
i + 1 is shared by pieces i and i + 1. -/
structure Step {X : ℕ → Type u} (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
    (F G : ∀ n, X n → X n) where
  /-- Piece i of the prism on an n-simplex. -/
  h : ∀ n : ℕ, ℕ → X n → X (n+1)
  /-- The first face is the initial map. -/
  start : ∀ n x, d n 0 (h n 0 x) = F n x
  /-- The last face is the final map. -/
  finish : ∀ n x, d n (n+1) (h n n x) = G n x
  /-- The internal faces agree. -/
  inner : ∀ n i, i < n → ∀ x, d n (i+1) (h n i x) = d n (i+1) (h n (i+1) x)
  /-- Faces preceding the doubled vertex. -/
  low : ∀ n i j, j ≤ i → i ≤ n → ∀ x,
    d (n+1) j (h (n+1) (i+1) x) = h n i (d n j x)
  /-- Faces after the doubled vertex. -/
  high : ∀ n i j, i ≤ j → j ≤ n → ∀ x,
    d (n+1) (j+2) (h (n+1) i x) = h n i (d n (j+1) x)

/-- A finite succession of prisms, including the empty succession. -/
abbrev Path {X : ℕ → Type u} (d : ∀ n : ℕ, ℕ → X (n+1) → X n) :=
  Relation.ReflTransGen (fun F G => Nonempty (Step d F G))

/-- The augmentation is split on sets, with a homotopy to the composite
through the augmented degree. The section is required to preserve faces. -/
structure Retraction {X : ℕ → Type u} {Y : Type u} (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
    (a : ∀ n, X n → Y) where
  /-- Section in each degree. -/
  s : ∀ n, Y → X n
  /-- Augmenting a section recovers the label. -/
  split : ∀ n y, a n (s n y) = y
  /-- Augmentation respects all faces. -/
  aug : ∀ n i, i ≤ n+1 → ∀ x, a n (d n i x) = a (n+1) x
  /-- Section respects all faces. -/
  face : ∀ n i, i ≤ n+1 → ∀ y, d n i (s (n+1) y) = s n y
  /-- A homotopy from the identity to section after augmentation. -/
  path : Path d (fun _ => id) (fun n => s n ∘ a n)

/-- Constant labels in the first stage have the empty contraction. -/
def constant (Y : Type u) :
    Retraction (X := fun _ => Y) (fun _ _ => id) (fun _ => id) where
  s _ := id
  split _ _ := rfl
  aug _ _ _ _ := rfl
  face _ _ _ _ := rfl
  path := .refl

end SHIGURE.Transitivity.Prism
