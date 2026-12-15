import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorResolution

/-!
# Tensor comparison for a change of ambient ring (Theorem 12.9)

Use the scalar extension of the ordinary tensor product in both variables.
The formula on pure tensors also determines the map before taking homology.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {X Y M : ModuleCat.{u} R}

/-- The associativity comparison in the proof of Theorem 12.9. -/
def distribute (X M : ModuleCat.{u} R) :
    (extend R S).obj ((tensor M).obj X) ≅
      (tensor ((extend R S).obj M)).obj ((extend R S).obj X) :=
  letI := (algebraMap R S).toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S X M).toModuleIso

/-- A pure tensor with the scalar action of the extension functor. -/
def pure (s : S) (x : X) : (extend R S).obj X :=
  letI := (algebraMap R S).toAlgebra
  s ⊗ₜ[R] x

/-- A single coefficient acts on the first factor of the comparison. -/
theorem distribute_tmul (s : S) (x : X) (m : M) :
    (distribute S X M).hom (pure S (X := (tensor M).obj X) s (x ⊗ₜ[R] m)) =
      (pure S s x) ⊗ₜ[S] (pure S 1 m) := by
  rfl

/-- Naturality in the resolution term, in particular for its differential. -/
theorem distribute_first (f : X ⟶ Y) (M : ModuleCat.{u} R) :
    (extend R S).map ((tensor M).map f) ≫ (distribute S Y M).hom =
      (distribute S X M).hom ≫ (tensor ((extend R S).obj M)).map ((extend R S).map f) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change X ⊗[R] M at x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

end SHIGURE.DerivedTensor.FlatChange
