import Formal.SHIGURE.Part4.DeformationsObstructions.MultiQuotient

/-! # Recovering indeterminacy from attainable classes in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- When corrections exist their differences recover the entire subspace. -/
theorem ambiguity_differences (c : Corrections S u v w) (r : Obstruction S) :
    r ∈ ambiguity S u v w ↔
      ∃ x ∈ attainable S u v w, ∃ y ∈ attainable S u v w, x - y = r := by
  constructor
  · intro h
    refine ⟨classOf S c.residual + r,?_,_,⟨c,rfl⟩,add_sub_cancel_left _ _⟩
    rw [coset S u v w c]
    exact ⟨r,h,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [mem_attainable S u v w c] at hx hy
    have he := hx.trans hy.symm
    rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at he
    exact he

end SHIGURE.Mixed
