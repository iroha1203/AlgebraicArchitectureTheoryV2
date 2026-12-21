import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleTower

/-! # Coherence of coefficient comparisons in arbitrary presentations

## Implementation notes

The input and output comparisons of the membership and graph equations
act by these linear maps. The unit identities and the three-stage equation
are equalities on all elements. It suffices to check nested pure tensors,
after removing one chosen presentation at each stage.
-/

universe u

namespace SHIGURE.Reconstruction.DomainTables

open TensorRealization
open scoped TensorProduct

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {X X' : Type u} [AddCommGroup X] [Module S X] [AddCommGroup X'] [Module S X']
  {Y Y' A A' : Type u} [AddCommGroup Y] [Module T Y] [AddCommGroup Y'] [Module T Y']
  [AddCommGroup A] [Module T A] [AddCommGroup A'] [Module T A']

/-- Naturality of the unit on all ambient linear comparisons. -/
theorem unit_natural {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (a : R ⊗[R] M ≃ₗ[R] P) (b : R ⊗[R] N ≃ₗ[R] Q) (f : M →ₗ[R] N) :
    (unit b).toLinearMap.comp (transport R a b f) = f.comp (unit a).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := a.surjective x
  change unit b (transport R a b f (a w)) = f (unit a (a w))
  rw [transport_apply, unit_apply, unit_apply]
  exact DFunLike.congr_fun (scalarUnit_natural f) w

/-- Naturality of the composition comparison on all linear arrows. -/
theorem tower_natural (e : S ⊗[R] M ≃ₗ[S] X) (e' : S ⊗[R] N ≃ₗ[S] X')
    (i : T ⊗[S] X ≃ₗ[T] Y) (i' : T ⊗[S] X' ≃ₗ[T] Y')
    (j : T ⊗[R] M ≃ₗ[T] A) (j' : T ⊗[R] N ≃ₗ[T] A') (f : M →ₗ[R] N) :
    (tower e' i' j').toLinearMap.comp (transport T i i' (transport S e e' f)) =
      (transport T j j' f).comp (tower e i j).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := i.surjective x
  change tower e' i' j' (transport T i i' (transport S e e' f) (i w)) =
    transport T j j' f (tower e i j (i w))
  rw [transport_apply, tower_apply, tower_apply, transport_apply]
  exact congrArg j' (collapse_natural e e' f (transport S e e' f) (transport_apply S e e' f) w)

/-- On pure tensors the intermediate coefficient acts on the last one. -/
theorem tower_tmul (e : S ⊗[R] M ≃ₗ[S] X) (i : T ⊗[S] X ≃ₗ[T] Y)
    (j : T ⊗[R] M ≃ₗ[T] A) (t : T) (s : S) (m : M) :
    tower e i j (i (t ⊗ₜ[S] e (s ⊗ₜ[R] m))) = j ((s • t) ⊗ₜ[R] m) := by
  rw [tower_apply, collapse_tmul]

/-- The first identity change may be removed by extending the unit. -/
theorem unit_first {P : Type u} [AddCommGroup P] [Module R P]
    (a : R ⊗[R] M ≃ₗ[R] P) (i : S ⊗[R] P ≃ₗ[S] X') (e : S ⊗[R] M ≃ₗ[S] X) :
    (tower a i e).toLinearMap = transport S i e (unit a).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := i.surjective x
  change tower a i e (i z) = _
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s p =>
    obtain ⟨p, rfl⟩ := a.surjective p
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | tmul r m =>
      rw [tower_tmul, transport_apply, LinearMap.baseChange_tmul,
        LinearEquiv.coe_coe, unit_apply, scalarUnit_tmul, TensorProduct.smul_tmul]

/-- If the second change is the identity the tower comparison is the unit. -/
theorem unit_second (e : S ⊗[R] M ≃ₗ[S] X) (i : S ⊗[S] X ≃ₗ[S] X') :
    tower e i e = unit i := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨z, rfl⟩ := i.surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul t y =>
    obtain ⟨y, rfl⟩ := e.surjective y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul s m =>
      rw [tower_tmul, unit_apply, scalarUnit_tmul, ← map_smul, TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_comm]

variable {U : Type u} [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]
  {Z W B C : Type u} [AddCommGroup Z] [Module U Z] [AddCommGroup W] [Module U W]
  [AddCommGroup B] [Module U B] [AddCommGroup C] [Module U C]

/-- The two composites comparing any three successive scalar extensions
with the direct one are equal in all input and output presentations. -/
theorem tower_three (e : S ⊗[R] M ≃ₗ[S] X) (i : T ⊗[S] X ≃ₗ[T] Y)
    (k : U ⊗[T] Y ≃ₗ[U] Z) (j : T ⊗[R] M ≃ₗ[T] A) (b : U ⊗[T] A ≃ₗ[U] W)
    (l : U ⊗[S] X ≃ₗ[U] B) (c : U ⊗[R] M ≃ₗ[U] C) :
    (tower j b c).toLinearMap.comp (transport U k b (tower e i j).toLinearMap) =
      (tower e l c).toLinearMap.comp (tower i k l).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := k.surjective x
  change tower j b c (transport U k b (tower e i j).toLinearMap (k z)) =
    tower e l c (tower i k l (k z))
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul u y =>
    obtain ⟨y, rfl⟩ := i.surjective y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul t x =>
      obtain ⟨x, rfl⟩ := e.surjective x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | add x z hx hz => simp only [map_add, TensorProduct.tmul_add, hx, hz]
      | tmul s m =>
        rw [transport_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
          tower_tmul, tower_tmul, tower_tmul, tower_tmul, smul_assoc]

end

end SHIGURE.Reconstruction.DomainTables
