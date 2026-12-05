import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeNaturality
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraSheaf

/-! # Intrinsic symmetric degrees under actual semilinear restriction

The existing symmetric-algebra ring map preserves products of the same
degree and hence their full linear span, without projectivity or flatness.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open SchemeDescent

variable {R S : Type u} [CommRing R] [CommRing S]
  {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]

/-- The original semilinear symmetric-algebra map preserves the entire intrinsic degree. -/
theorem semilinearMap_mem_intrinsicDegreePiece (φ : R →+* S) (f : M →ₛₗ[φ] N)
    (n : ℕ) {x : SymmetricAlgebra R M} (hx : x ∈ intrinsicDegreePiece R M n) :
    SymmetricAlgebraSheaf.semilinearMap φ f x ∈ intrinsicDegreePiece S N n := by
  rw [intrinsicDegreePiece_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    refine ⟨SymmetricPower.tprod S (fun i => f (v i)), ?_⟩
    simp only [symPowerToAlgebra_tprod, map_prod, SymmetricAlgebraSheaf.semilinearMap_ι]
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have h : SymmetricAlgebraSheaf.semilinearMap φ f (r • x) =
        φ r • SymmetricAlgebraSheaf.semilinearMap φ f x := by
      simp only [Algebra.smul_def, map_mul, SymmetricAlgebraSheaf.semilinearMap_algebraMap]
    rw [h]
    exact Submodule.smul_mem _ (φ r) hx

/-- Restrict the existing semilinear ring map to its actual degree submodules. -/
def degreePieceSemilinearMap (φ : R →+* S) (f : M →ₛₗ[φ] N) (n : ℕ) :
    intrinsicDegreePiece R M n →ₛₗ[φ] intrinsicDegreePiece S N n where
  toFun x := ⟨SymmetricAlgebraSheaf.semilinearMap φ f x,
    semilinearMap_mem_intrinsicDegreePiece φ f n x.property⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower, Algebra.smul_def,
      map_mul, SymmetricAlgebraSheaf.semilinearMap_algebraMap]

/-- The degree restriction retains the original symmetric-algebra ring map at every point. -/
@[simp] theorem degreePieceSemilinearMap_coe (φ : R →+* S) (f : M →ₛₗ[φ] N) (n : ℕ)
    (x : intrinsicDegreePiece R M n) :
    (degreePieceSemilinearMap φ f n x : SymmetricAlgebra S N) =
      SymmetricAlgebraSheaf.semilinearMap φ f x := rfl

end SHIGURE.PolynomialRealizations
