import Formal.SHIGURE.Part7.FiniteDetermination.RepairCoordinates
import Formal.SHIGURE.Part7.FiniteDetermination.RepairAlgorithm

/-! # Decoding the whole action in Theorem 23.2

## Implementation notes

Compare both coordinates of a translation before specializing to the fixed
quiver. The original support space supplies the inclusion, and the algorithm
supplies the label basis. Matching just the effect on a solution would lose
the stabilizers when the vertex differential has a kernel.
-/

namespace SHIGURE.RepairMatrices

open CategoryTheory Matrix Ariadne.EquationAction

variable {K V W X Y : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {v f e d m : ℕ} (U : Submodule K X) (p : V →ₗ[K] W) (δ : V →ₗ[K] X)
  (D : U →ₗ[K] Y) (a : V ≃ₗ[K] (Fin v → K)) (c : W ≃ₗ[K] (Fin f → K))
  (z : X ≃ₗ[K] (Fin e → K)) (b : U ≃ₗ[K] (Fin d → K)) (y : Y ≃ₗ[K] (Fin m → K))
  [DecidableEq K]

local notation "M" => encode U p δ D a c z b y

/-- The coordinate matrices preserve each solution and every permissible vertex label.
Here the chain identity is the one on the original cochains of (21.1). -/
theorem encode_action (hd : ∀ w, D (shift U p δ w) = 0) (r : Y) :
    ∃ G : (M).Action (action_chain U p δ D a c z b y hd) (y r) ≌ Fiber D (shift U p δ) hd r,
      Function.Bijective G.functor.obj ∧
      (∀ x, value (G.functor.obj x) = b.symm (value x)) ∧
      (∀ x x' (g : x ⟶ x'), (label (G.functor.map g)).val =
        a.symm ((M).vertexBasis *ᵥ label g)) := by
  let l := labelCoordinates U p δ D a c z b y
  have eqn := encode_equation U p δ D a c z b y r
  have effect := labelCoordinates_effect U p δ D a c z b y
  have chain := action_chain U p δ D a c z b y hd
  let G := actionEquivalence (D := (M).D.mulVecLin) (d := (M).action.mulVecLin)
    (r := y r) (D' := D) (d' := shift U p δ) (r' := r) l b.symm eqn effect chain hd
  have hg : Function.Bijective G.functor.obj :=
    actionEquivalence_bijective (D := (M).D.mulVecLin) (d := (M).action.mulVecLin)
      (r := y r) (D' := D) (d' := shift U p δ) (r' := r) l b.symm eqn effect chain hd
  exact ⟨G, hg, fun _ => rfl, fun _ _ _ => rfl⟩

end SHIGURE.RepairMatrices
