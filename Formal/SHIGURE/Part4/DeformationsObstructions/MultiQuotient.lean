import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCoset
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleExists

/-! # The single invariant in the final quotient of Theorem 12.16(3) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- The specified class after quotienting by all changes of pair correction. -/
def finalClass (c : Corrections S u v w) : Obstruction S ⧸ ambiguity S u v w :=
  (ambiguity S u v w).mkQ (classOf S c.residual)

/-- Membership in the obstruction set is an equality in the final quotient. -/
theorem mem_attainable (c : Corrections S u v w) (x : Obstruction S) :
    x ∈ attainable S u v w ↔ (ambiguity S u v w).mkQ x = finalClass S u v w c := by
  rw [coset S u v w c,finalClass,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (show classOf S c.residual + y - classOf S c.residual ∈ ambiguity S u v w by
      rw [add_sub_cancel_left]; exact hy)
  · intro h
    exact ⟨_,h,add_sub_cancel _ _⟩

/-- No choice of pair corrections enters the resulting invariant. -/
theorem independent (c d : Corrections S u v w) :
    finalClass S u v w c = finalClass S u v w d :=
  (mem_attainable S u v w d _).mp ⟨c,rfl⟩

/-- All three first-order directions lift together exactly when the
attainable set contains zero, with no prior choice of pair corrections. -/
theorem triple_iff :
    (∃ f : A →ₐ[k] Variables k 3, ∃ x y z t : Ambient ι k, ∀ i,
      tripleIso k (f (S.val i)) = tripleAt (center S) u.val v.val w.val x y z t i) ↔
      0 ∈ attainable S u v w :=
  triple_exists S u v w

/-- Under the pair hypothesis, the last test is vanishing of the
specified class in O modulo the indeterminacy. -/
theorem contains_zero (c : Corrections S u v w) :
    0 ∈ attainable S u v w ↔ finalClass S u v w c = 0 := by
  rw [mem_attainable S u v w c,map_zero,eq_comm]

end SHIGURE.Mixed
