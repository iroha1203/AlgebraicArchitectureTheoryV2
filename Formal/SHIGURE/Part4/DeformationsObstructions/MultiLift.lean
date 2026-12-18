import Formal.SHIGURE.Part4.DeformationsObstructions.MultiData

/-! # Adjoining one independent parameter (Setting 12.15) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]

/-- The inherited k-algebra structure on the two-parameter ring. -/
instance pairAlgebra : Algebra k (Pair k) :=
  inferInstanceAs (Algebra k (DualNumber (DualNumber k)))

/-- The inherited k-algebra structure on the three-parameter ring. -/
instance tripleAlgebra : Algebra k (Triple k) :=
  inferInstanceAs (Algebra k (DualNumber (Pair k)))

variable {k} {A : Type v} [CommRing A] [Algebra k A]
  {B : Type w} [CommRing B] [Algebra k B]

/-- Extend over the next dual variable by evaluating at a square-zero element. -/
def step (f : A →ₐ[k] B) (b : B) (h : b * b = 0) : DualNumber A →ₐ[k] B :=
  DualNumber.lift ⟨(f,b),h,fun _ => mul_comm _ _⟩

/-- Extending preserves all the previous values. -/
theorem step_inl (f : A →ₐ[k] B) (b : B) (h : b * b = 0) (a : A) :
    step f b h (inl a) = f a :=
  DualNumber.lift_apply_inl _ _

/-- The new parameter has its prescribed image. -/
theorem step_eps (f : A →ₐ[k] B) (b : B) (h : b * b = 0) :
    step f b h ε = b :=
  DualNumber.lift_apply_eps _

/-- Equality on the old algebra and the new parameter suffices. -/
theorem step_ext {f g : DualNumber A →ₐ[k] B}
    (a : ∀ x : A, f (inl x) = g (inl x)) (b : f ε = g ε) : f = g :=
  DualNumber.lift.symm.injective (Subtype.ext (Prod.ext (AlgHom.ext a) b))

end SHIGURE.Mixed
