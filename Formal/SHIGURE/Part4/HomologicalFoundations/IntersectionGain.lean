import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionKernel
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Identifying the increment of an intersection (Appendix C.8, Proposition C.10)

Implementation notes. The denominator is the image of the tensor of the
original intersection. Taking its inverse image along the numerator inclusion
expresses the quotient as an actual quotient module over S.
-/

noncomputable section
namespace SHIGURE.Intersection
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S] (U V : Submodule R M)

/-- The numerator of the increment after base change in C.10. -/
abbrev numerator := U.baseChange S ⊓ V.baseChange S

/-- The denominator as a submodule of the numerator. -/
abbrev denominator := ((U ⊓ V : Submodule R M).baseChange S).comap (numerator S U V).subtype

section General

variable {A E F G : Type u} [CommRing A] [AddCommGroup E] [Module A E]
  [AddCommGroup F] [Module A F] [AddCommGroup G] [Module A G]

/-- Quotient of one submodule by the image inside it of the other. -/
abbrev portion (J I : Submodule A E) := ↥J ⧸ I.comap J.subtype

/-- A surjection carries the quotient of a kernel preimage by its own
kernel onto the kernel. The abstract form avoids expanding tensor products. -/
def portionEquiv (J I : Submodule A E) (q : E →ₗ[A] F) (d : F →ₗ[A] G)
    (h : LinearMap.ker q = I) (hs : Function.Surjective q)
    (hJ : ∀ x, d (q x) = 0 ↔ x ∈ J) : portion J I ≃ₗ[A] LinearMap.ker d := by
  let f : J →ₗ[A] LinearMap.ker d := (q.comp J.subtype).codRestrict _
    fun x => (hJ x).mpr x.property
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hs y.val
    exact ⟨⟨x, (hJ x).mp (by rw [hx]; exact y.property)⟩, Subtype.ext hx⟩
  have he : LinearMap.ker f = I.comap J.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, ← h, LinearMap.mem_ker]
    exact Subtype.ext_iff
  exact (Submodule.quotEquivOfEq _ _ he.symm).trans (f.quotKerEquivOfSurjective hf)

end General

/-- C.10, the increment of the intersection inside the actual tensor product. -/
abbrev Gain := portion (numerator S U V) ((U ⊓ V : Submodule R M).baseChange S)

/-- The denominator contains all of the tensor image of the original intersection. -/
theorem baseChange_inf_le : (U ⊓ V : Submodule R M).baseChange S ≤ numerator S U V := by
  intro x hx
  rw [← ker_mkQ_baseChange, LinearMap.mem_ker] at hx
  exact (diagonal_kernel S U V x).mp (by rw [hx, map_zero])

/-- C.10, the increment is the kernel of the base-changed diagonal. -/
def gainEquiv : Gain S U V ≃ₗ[S] LinearMap.ker ((diagonal U V).baseChange S) :=
  portionEquiv (numerator S U V) _ ((U ⊓ V : Submodule R M).mkQ.baseChange S)
    ((diagonal U V).baseChange S) (ker_mkQ_baseChange S _)
    (LinearMap.lTensor_surjective S (U ⊓ V : Submodule R M).mkQ_surjective)
    (diagonal_kernel S U V)

/-- The comparison in C.10 acts by the ordinary quotient on representatives. -/
theorem gainEquiv_mk (x : numerator S U V) :
    (gainEquiv S U V (Submodule.Quotient.mk x)).val =
      ((U ⊓ V : Submodule R M).mkQ.baseChange S) x.val := rfl

end SHIGURE.Intersection
