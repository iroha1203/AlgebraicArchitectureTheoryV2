import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Scalar extension by generators and relations (Theorem 22.2a)

## Implementation notes

Start with one independent generator for every carrier element. Impose
exactly the three families of equations read off the addition, scalar
and zero graphs. Merely applying the tensor product functor would give
the right coefficient module but would leave the proposed presentation
unverified. The proof constructs both maps and a rule for comparison
on generators. It needs neither a basis nor flatness.
-/

noncomputable section
universe u v

namespace SHIGURE.Reconstruction.PresentedExtension

open scoped TensorProduct
open Finsupp

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    (M : Type v) [AddCommGroup M] [Module R M]

/-- The free module with basis indexed by the entire input carrier. -/
abbrev Free := M →₀ S

/-- The differences of the two sides of the three graph relations. -/
def relations (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    (M : Type v) [AddCommGroup M] [Module R M] : Submodule S (Free S M) :=
  Submodule.span S
    (Set.range (fun z : M × M =>
        single (z.1 + z.2) 1 - (single z.1 1 + single z.2 1)) ∪
     Set.range (fun z : R × M =>
        single (z.1 • z.2) 1 - algebraMap R S z.1 • single z.2 1) ∪
     {single (0 : M) 1})

/-- The scalar-extended module obtained by imposing the graph equations. -/
abbrev Presented (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    (M : Type v) [AddCommGroup M] [Module R M] :=
  Free S M ⧸ relations R S M

variable (R) in
/-- The class of a generator in the presented module. -/
def point (x : M) : Presented R S M := (relations R S M).mkQ (single x 1)

variable {M}

/-- The quotient map kills every graph relation, including its scalar multiples. -/
private theorem vanishes (x : Free S M) (hx : x ∈ relations R S M) :
    (relations R S M).mkQ x = 0 :=
  LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hx)

/-- Addition is inherited directly from the additive graph relations. -/
theorem point_add (x y : M) : point R S M (x + y) = point R S M x + point R S M y := by
  apply sub_eq_zero.mp
  unfold point
  rw [← map_add, ← map_sub]
  exact vanishes _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨(x,y), rfl⟩)))

/-- The coefficient in the new relation is the image of the original scalar. -/
theorem point_smul (r : R) (x : M) :
    point R S M (r • x) = algebraMap R S r • point R S M x := by
  apply sub_eq_zero.mp
  unfold point
  rw [← map_smul, ← map_sub]
  exact vanishes _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨(r,x), rfl⟩)))

/-- The zero generator represents zero. -/
theorem point_zero : point R S M 0 = 0 :=
  vanishes _ _ (Submodule.subset_span (Or.inr rfl))

/-- A map out of the presentation is uniquely determined on generators. -/
@[ext] theorem hom_ext {N : Type*} [AddCommGroup N] [Module S N]
    {f g : Presented R S M →ₗ[S] N} (h : ∀ x, f (point R S M x) = g (point R S M x)) :
    f = g := by
  let p := (relations R S M).mkQ
  have he : f.comp p = g.comp p := by
    apply Finsupp.lhom_ext
    intro x s
    rw [← Finsupp.smul_single_one x s, map_smul, map_smul]
    exact congrArg (s • ·) (h x)
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := (relations R S M).mkQ_surjective z
  exact LinearMap.congr_fun he a

variable (R M) in
/-- The universal map into the presentation is linear over the starting ring. -/
def insert : M →ₗ[R] Presented R S M where
  toFun := point R S M
  map_add' := point_add S
  map_smul' r x := by
    rw [point_smul, RingHom.id_apply, algebraMap_smul]

section Universal

variable {N : Type*} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- Linearity makes the interpreter of formal sums vanish on the three relations. -/
private theorem respects (f : M →ₗ[R] N) :
    relations R S M ≤ LinearMap.ker (Finsupp.linearCombination S (fun x => f x)) := by
  apply Submodule.span_le.mpr
  rintro _ ((⟨⟨x,y⟩,rfl⟩ | ⟨⟨r,x⟩,rfl⟩) | h)
  · apply LinearMap.mem_ker.mpr
    simp only [map_sub, map_add, linearCombination_single, one_smul,
      sub_self]
  · apply LinearMap.mem_ker.mpr
    rw [map_sub, map_smul, linearCombination_single, linearCombination_single, one_smul,
      one_smul, map_smul, algebraMap_smul, sub_self]
  · obtain rfl := Set.mem_singleton_iff.mp h
    apply LinearMap.mem_ker.mpr
    simp only [linearCombination_single, map_zero, smul_zero]

/-- Extend any linear comparison by interpreting the generators, then descending. -/
def lift (f : M →ₗ[R] N) : Presented R S M →ₗ[S] N :=
  (relations R S M).liftQ _ (respects S f)

/-- The unique extension takes precisely the prescribed values. -/
@[simp] theorem lift_point (f : M →ₗ[R] N) (x : M) :
    lift S f (point R S M x) = f x := by
  change Finsupp.linearCombination S (fun y => f y) (single x 1) = f x
  rw [linearCombination_single, one_smul]

/-- The full universal property, natural on the generating values. -/
def homEquiv : (M →ₗ[R] N) ≃ (Presented R S M →ₗ[S] N) where
  toFun := lift S
  invFun g := (g.restrictScalars R).comp (insert R S M)
  left_inv f := LinearMap.ext (lift_point S f)
  right_inv _ := hom_ext S (fun x => lift_point S _ x)

end Universal

variable (R M) in
/-- The canonical identification with extension of scalars by the tensor product. -/
def tensorEquiv : Presented R S M ≃ₗ[S] S ⊗[R] M :=
  LinearEquiv.ofLinear (lift S (TensorProduct.mk R S M 1))
    ((insert R S M).liftBaseChange S)
    (by
      apply (LinearMap.liftBaseChangeEquiv S).symm.injective
      apply LinearMap.ext
      intro x
      simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
        LinearMap.liftBaseChange_one_tmul, LinearMap.id_apply]
      exact lift_point S _ x)
    (by
      apply hom_ext S
      intro x
      rw [LinearMap.comp_apply, lift_point, TensorProduct.mk_apply,
        LinearMap.liftBaseChange_one_tmul]
      rfl)

/-- Each graph generator becomes a pure tensor with coefficient one. -/
@[simp] theorem tensorEquiv_point (x : M) :
    tensorEquiv R S M (point R S M x) = 1 ⊗ₜ[R] x :=
  lift_point S (TensorProduct.mk R S M 1) x

/-- The inverse evaluates the formal scalar on the corresponding generator. -/
@[simp] theorem tensorEquiv_symm_tmul (s : S) (x : M) :
    (tensorEquiv R S M).symm (s ⊗ₜ[R] x) = s • point R S M x := rfl

end SHIGURE.Reconstruction.PresentedExtension
