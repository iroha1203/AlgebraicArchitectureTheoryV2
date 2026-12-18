import Formal.SHIGURE.Part4.HomologicalFoundations.NaivePolynomial

/-! # Evaluation on the chosen relations in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open Algebra
variable {B A J M : Type u} [CommRing B] [CommRing A] [Algebra B A]
  [AddCommGroup M] [Module A M] (P : Extension.{u} B A)

/-- The cotangent classes of any generating family detect all conormal
functionals, including when the equations have redundant entries. -/
theorem detect (r : J → P.ker) (hr : Ideal.span (Set.range (fun i => (r i).val)) = P.ker)
    {f g : P.Cotangent →ₗ[A] M}
    (e : ∀ i, f (Extension.Cotangent.mk (r i)) = g (Extension.Cotangent.mk (r i))) : f = g := by
  apply LinearMap.ext
  intro y
  obtain ⟨⟨x,hx⟩,rfl⟩ := Extension.Cotangent.mk_surjective y
  have q : x ∈ Ideal.span (Set.range (fun i => (r i).val)) := hr.symm ▸ hx
  refine Submodule.span_induction
    (p := fun x h => f (Extension.Cotangent.mk ⟨x,hr ▸ h⟩) =
      g (Extension.Cotangent.mk ⟨x,hr ▸ h⟩)) ?_ ?_ ?_ ?_ q
  · rintro _ ⟨i,rfl⟩
    exact e i
  · change f (Extension.Cotangent.mk (0 : P.ker)) = g (Extension.Cotangent.mk 0)
    rw [map_zero,map_zero,map_zero]
  · intro x y hx hy ih jh
    let u : P.ker := ⟨x,hr ▸ hx⟩
    let v : P.ker := ⟨y,hr ▸ hy⟩
    change f (Extension.Cotangent.mk (u + v)) = g (Extension.Cotangent.mk (u + v))
    rw [map_add,map_add,map_add,ih,jh]
  · intro a x hx ih
    let u : P.ker := ⟨x,hr ▸ hx⟩
    change f (Extension.Cotangent.mk (a • u)) = g (Extension.Cotangent.mk (a • u))
    rw [map_smul,← algebraMap_smul A a,map_smul,map_smul,ih]

end SHIGURE.Request
