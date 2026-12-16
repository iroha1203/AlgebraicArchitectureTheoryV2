import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderEquations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# First-order deformations as a kernel in Theorem 12.4

The maps in the fiber are unital algebra maps. Addition takes place
on directions in the kernel, never pointwise on algebra maps.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial Jet RationalPoint
variable {k ι J : Type*} [Field k] [Fintype ι] (x : ι → k)
  (I : Ideal (MvPolynomial ι k)) (f : J → MvPolynomial ι k)
  (hx : I ≤ pointIdeal x)
  (hf : localIdeal x (Ideal.span (Set.range f)) = localIdeal x I)

/-- The original rational point as a map on the quotient. -/
def point : (MvPolynomial ι k ⧸ I) →ₐ[k] k :=
  Ideal.Quotient.liftₐ I (aeval x) (fun _ hp => hx hp)

/-- The specified reduction fiber, with values in the dual numbers. -/
abbrev Deformations :=
  {g : (MvPolynomial ι k ⧸ I) →ₐ[k] RingAt k 2 //
    (origin k 2 (by decide)).comp g = point x I hx}

/-- The actual kernel of matrix multiplication, including empty systems of rows. -/
abbrev Directions := LinearMap.ker (jacobian x f).mulVecLin

/-- The algebra map corresponding to a solution of the linearized equations. -/
def realize (v : Directions x f) : Deformations x I hx := by
  have h := (direction_iff x v.val I f hx hf).mpr v.property
  refine ⟨Ideal.Quotient.liftₐ I (aeval (fun i => jet (x i) (v.val i))) (fun _ hp => h hp), ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change origin k 2 (by decide) (aeval (fun j => jet (x j) (v.val j)) (X i)) = aeval x (X i)
  rw [aeval_X, constant, aeval_X]

/-- Coordinates of the map descended from a direction. -/
theorem realize_X (v : Directions x f) (i : ι) :
    (realize x I f hx hf v).val (Ideal.Quotient.mk I (X i)) = jet (x i) (v.val i) :=
  aeval_X _ _

omit [Fintype ι] in
/-- Every lift admits infinitesimal coordinates. Uniqueness follows from
`jet_injective` in the injectivity proof of `tangent`. -/
theorem coordinates (g : Deformations x I hx) :
    ∃ v : ι → k, g.val.comp (Ideal.Quotient.mkₐ k I) = aeval (fun i => jet (x i) (v i)) := by
  have h (i : ι) :
      origin k 2 (by decide) (g.val (Ideal.Quotient.mk I (X i))) = x i :=
    (AlgHom.congr_fun g.property (Ideal.Quotient.mk I (X i))).trans (aeval_X _ _)
  choose v hv using fun i => exists_jet (h i)
  refine ⟨v, MvPolynomial.algHom_ext fun i => ?_⟩
  rw [aeval_X]
  exact hv i

/-- The complete kernel, with neither extra smoothness nor global generation
assumed, classifies all algebra maps with the chosen reduction. -/
def tangent : Directions x f ≃ Deformations x I hx := by
  apply Equiv.ofBijective (realize x I f hx hf)
  constructor
  · intro v w h
    apply Subtype.ext
    funext i
    apply jet_injective (x i)
    rw [← realize_X x I f hx hf v i, ← realize_X x I f hx hf w i, h]
  · intro g
    obtain ⟨v, hv⟩ := coordinates x I hx g
    have h : (jacobian x f).mulVec v = 0 := by
      rw [← direction_iff x v I f hx hf, ← hv]
      intro p hp
      rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    exact ⟨⟨v, h⟩, Subtype.ext (Ideal.Quotient.algHom_ext _ hv.symm)⟩

end SHIGURE.FirstOrder
