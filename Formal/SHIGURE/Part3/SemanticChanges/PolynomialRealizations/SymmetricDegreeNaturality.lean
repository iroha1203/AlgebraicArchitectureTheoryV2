import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreePieces
import Formal.SHIGURE.Part2.AffineBaseChange

/-! # Naturality of the intrinsic symmetric degree pieces

For Proposition 7.9(3), the canonical product of actual symmetric tensors
commutes with the existing symmetric-algebra map. In particular, each
intrinsic degree piece is the span of actual products, and module maps
restrict to these submodules. No basis, projectivity or rank hypothesis
is required here.

## Implementation notes

The restricted map is the restriction of `SHIGURE.symmetricMap` to an actual
submodule of `SymmetricAlgebra`. The tensor quotient is used to prove that
this restriction preserves degrees, rather than introducing a separate
coefficient type or accepting preservation as an extra hypothesis.
-/

universe u v w z
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]
  {P : Type z} [AddCommGroup P] [Module R P]

/-- Proposition 7.9(3) coefficient lemma. Checking products of pure tensors identifies the action on
a symmetric power with the induced algebra map in that degree. -/
theorem symPowerToAlgebra_natural (f : M →ₗ[R] N) (n : ℕ) :
    (symPowerToAlgebra R N n).comp (symPowerMap f) =
      (SHIGURE.symmetricMap M f).toLinearMap.comp (symPowerToAlgebra R M n) := by
  apply symPowerLinearMap_ext
  intro x
  simp only [LinearMap.comp_apply, symPowerMap_tprod, symPowerToAlgebra_tprod,
    AlgHom.toLinearMap_apply, map_prod, SHIGURE.symmetricMap_ι]

/-- The pointwise naturality formula removes the induced tensor map. -/
theorem symPowerToAlgebra_natural_apply (f : M →ₗ[R] N) (n : ℕ)
    (x : SymmetricDegree R M n) :
    symPowerToAlgebra R N n (symPowerMap f x) =
      SHIGURE.symmetricMap M f (symPowerToAlgebra R M n x) :=
  DFunLike.congr_fun (symPowerToAlgebra_natural f n) x

/-- The intrinsic piece consists precisely of the span of products of
`n` actual generators, as required for the coefficient sheaf in 7.9(3). -/
theorem intrinsicDegreePiece_eq_span (n : ℕ) :
    intrinsicDegreePiece R M n =
      Submodule.span R (Set.range (fun x : ULift.{u} (Fin n) → M =>
        ∏ i, SymmetricAlgebra.ι R M (x i))) := by
  rw [intrinsicDegreePiece, LinearMap.range_eq_map,
    ← SymmetricPower.span_tprod_eq_top R (ULift.{u} (Fin n)) M, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (symPowerToAlgebra_tprod R M n x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨SymmetricPower.tprod R x, ⟨x, rfl⟩, symPowerToAlgebra_tprod R M n x⟩

/-- The canonical product viewed in its actual image submodule.
This is the forward map of the projective degree equivalence. -/
def symPowerToDegreePiece (n : ℕ) :
    SymmetricDegree R M n →ₗ[R] intrinsicDegreePiece R M n :=
  (symPowerToAlgebra R M n).rangeRestrict

/-- The image-submodule forward map retains the original algebra element. -/
@[simp] theorem symPowerToDegreePiece_coe (n : ℕ) (x : SymmetricDegree R M n) :
    (symPowerToDegreePiece n x : SymmetricAlgebra R M) = symPowerToAlgebra R M n x := rfl

/-- The existing algebra map preserves the intrinsic degree piece. -/
theorem symmetricMap_mem_intrinsicDegreePiece (f : M →ₗ[R] N) (n : ℕ)
    {x : SymmetricAlgebra R M} (hx : x ∈ intrinsicDegreePiece R M n) :
    SHIGURE.symmetricMap M f x ∈ intrinsicDegreePiece R N n := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨symPowerMap f t, symPowerToAlgebra_natural_apply f n t⟩

/-- Restrict the actual symmetric-algebra map to its intrinsic degree submodules. -/
def degreePieceMap (f : M →ₗ[R] N) (n : ℕ) :
    intrinsicDegreePiece R M n →ₗ[R] intrinsicDegreePiece R N n :=
  LinearMap.codRestrict (intrinsicDegreePiece R N n)
    (((SHIGURE.symmetricMap M f).toLinearMap).comp (intrinsicDegreePiece R M n).subtype)
    (fun x => symmetricMap_mem_intrinsicDegreePiece f n x.property)

/-- The restricted map is the existing algebra map on the underlying element. -/
@[simp] theorem degreePieceMap_coe (f : M →ₗ[R] N) (n : ℕ)
    (x : intrinsicDegreePiece R M n) :
    (degreePieceMap f n x : SymmetricAlgebra R N) = SHIGURE.symmetricMap M f x := rfl

/-- Naturality still commutes after restricting to the actual image submodules. -/
theorem degreePieceMap_toDegreePiece (f : M →ₗ[R] N) (n : ℕ)
    (x : SymmetricDegree R M n) :
    degreePieceMap f n (symPowerToDegreePiece n x) =
      symPowerToDegreePiece n (symPowerMap f x) := by
  apply Subtype.ext
  exact (symPowerToAlgebra_natural_apply f n x).symm

/-- Every intrinsic degree element is the image of an actual symmetric tensor. -/
theorem symPowerToDegreePiece_surjective (n : ℕ) :
    Function.Surjective (symPowerToDegreePiece (R := R) (M := M) n) := by
  rintro ⟨x, t, ht⟩
  exact ⟨t, Subtype.ext ht⟩

/-- The restricted identity map recovers every actual degree element. -/
@[simp] theorem degreePieceMap_id (n : ℕ) :
    degreePieceMap (LinearMap.id : M →ₗ[R] M) n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := symPowerToDegreePiece_surjective n x
  rw [degreePieceMap_toDegreePiece, symPowerMap_id]
  rfl

/-- The restricted maps preserve composition on the entire degree submodule. -/
theorem degreePieceMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) (n : ℕ) :
    degreePieceMap (g.comp f) n = (degreePieceMap g n).comp (degreePieceMap f n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := symPowerToDegreePiece_surjective n x
  simp only [LinearMap.comp_apply, degreePieceMap_toDegreePiece, symPowerMap_comp]

/-- A split retraction of modules stays a split retraction on actual symmetric powers.
The sole hypothesis is the given module splitting. -/
theorem symPowerMap_retraction {ι : Type u} (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (h : r.comp i = LinearMap.id) :
    (symPowerMap (ι := ι) r).comp (symPowerMap i) = LinearMap.id := by
  rw [← symPowerMap_comp, h, symPowerMap_id]

/-- In particular, the symmetric-power map of a split injection is injective. -/
theorem symPowerMap_injective_of_retraction {ι : Type u}
    (i : M →ₗ[R] N) (r : N →ₗ[R] M) (h : r.comp i = LinearMap.id) :
    Function.Injective (symPowerMap (ι := ι) i) := by
  have hinv : Function.LeftInverse (symPowerMap (ι := ι) r) (symPowerMap i) := by
    intro x
    exact DFunLike.congr_fun (symPowerMap_retraction i r h) x
  exact hinv.injective

/-- The degree-submodule restriction also recovers the original split retraction. -/
theorem degreePieceMap_retraction (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (h : r.comp i = LinearMap.id) (n : ℕ) :
    (degreePieceMap r n).comp (degreePieceMap i n) = LinearMap.id := by
  rw [← degreePieceMap_comp, h, degreePieceMap_id]

end SHIGURE.PolynomialRealizations
