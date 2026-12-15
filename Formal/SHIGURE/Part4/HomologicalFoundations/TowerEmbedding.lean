import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower

/-!
# Embedding a countable tower into a surjective tower (Appendix C.4)

Implementation notes. The dependent product over `Fin (n + 1)` represents
the factors of `J n` in their original order. Nested binary products would
require recursive projections to recover the individual transitions.
Here `Fin.castSucc` preserves the factor index by definition, and `Fin.last`
selects the retraction of the embedding even at stage zero.
-/

noncomputable section

namespace SHIGURE.CountableTower

universe u v

/-- C.4, the product of all stages from zero through `n` in the auxiliary tower. -/
abbrev InitialProduct (M : ℕ → Type v) (n : ℕ) := (i : Fin (n + 1)) → M i.val

variable {R : Type u} [CommRing R] {M : ℕ → Type v}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

/-- C.4, the transition of the auxiliary tower drops the last factor. -/
def initialProjection (n : ℕ) : InitialProduct M (n + 1) →ₗ[R] InitialProduct M n :=
  LinearMap.pi (φ := fun i : Fin (n + 1) => M i.val) fun i =>
    LinearMap.proj (φ := fun j : Fin (n + 2) => M j.val) i.castSucc

/-- C.4 projection API, reducing each coordinate to the corresponding input. -/
@[simp] theorem initialProjection_apply (n : ℕ) (x : InitialProduct M (n + 1))
    (i : Fin (n + 1)) :
    initialProjection (R := R) (M := M) n x i = x i.castSucc := rfl

/-- C.4, appending zero gives a lift for each projection, independently of the maps of `M`. -/
theorem initialProjection_surjective (n : ℕ) :
    Function.Surjective (initialProjection (R := R) (M := M) n) := by
  intro y
  exact ⟨Fin.snoc (α := fun j : Fin (n + 2) => M j.val) y 0,
    Fin.init_snoc (α := fun j : Fin (n + 2) => M j.val) (p := y) (x := 0)⟩

/-- C.4, the first derived limit of the auxiliary tower vanishes by recursive lifting. -/
theorem initialProjection_limOne_subsingleton :
    Subsingleton (LimOne (M := InitialProduct M) (initialProjection (R := R) (M := M))) :=
  (limOne_vanishes_iff (M := InitialProduct M) (initialProjection (R := R) (M := M))).mpr
    (shift_surjective (M := InitialProduct M) _ (initialProjection_surjective (R := R) (M := M)))

variable (r : ∀ n, M (n + 1) →ₗ[R] M n)

/-- C.4, send an element to its images at all earlier stages and itself. -/
def initialEmbedding (n : ℕ) : M n →ₗ[R] InitialProduct M n :=
  LinearMap.pi (φ := fun i : Fin (n + 1) => M i.val) fun i =>
    transition r i.val (Nat.le_of_lt_succ i.isLt)

/-- C.4 embedding API, reducing each coordinate to its composite transition. -/
@[simp] theorem initialEmbedding_apply (n : ℕ) (x : M n) (i : Fin (n + 1)) :
    initialEmbedding r n x i = transition r i.val (Nat.le_of_lt_succ i.isLt) x := rfl

/-- C.4, the last coordinate recovers the element, including at stage zero. -/
theorem initialEmbedding_last (n : ℕ) (x : M n) :
    initialEmbedding r n x (Fin.last n) = x :=
  LinearMap.congr_fun (transition_self r n) x

/-- C.4, the embedding is injective at each stage of every countable module tower. -/
theorem initialEmbedding_injective (n : ℕ) : Function.Injective (initialEmbedding r n) := by
  intro x y h
  exact (initialEmbedding_last r n x).symm.trans
    ((congrFun h (Fin.last n)).trans (initialEmbedding_last r n y))

/-- C.4, compatibility with the adjacent transitions makes the embedding a tower map. -/
theorem initialEmbedding_natural (n : ℕ) :
    (initialProjection (R := R) (M := M) n).comp (initialEmbedding r (n + 1)) =
      (initialEmbedding r n).comp (r n) := by
  apply LinearMap.ext
  intro x
  funext i
  exact LinearMap.congr_fun (transition_succ r (Nat.le_of_lt_succ i.isLt)) x

end SHIGURE.CountableTower
