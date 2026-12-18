import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalData

/-! # The signed presentation and the universal protocol -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- Negating each relation preserves the entire ideal, with no finite truncation. -/
theorem span : Ideal.span (Set.range f) = I := by
  apply le_antisymm
  · rw [Ideal.span_le,Set.range_subset_iff]
    intro n
    rw [signed]
    exact I.neg_mem (Ideal.subset_span ⟨n,rfl⟩)
  · rw [I,Protocol.relations,Ideal.span_le,Set.range_subset_iff]
    intro n
    have h : f n ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨n,rfl⟩
    rw [signed] at h
    exact neg_mem_iff.mp h

open CategoryTheory SemanticChanges.AffineProtocol
variable (B : Type) [CommRing B] [Algebra S B]

/-- Over every S-algebra the points of this quotient represent all native arrows. -/
def represented : (A →ₐ[S] B) ≃
    (fixedModel B (fun _ => 0) ⟶ fixedModel B (algebraMap S B ∘ y)) :=
  (Protocol.algebraPoints y B).trans (Protocol.arrows _).symm

/-- Reading the actual operation on any state gives the corresponding translation. -/
theorem operation (p : A →ₐ[S] B) (n : ℕ) (x : B) :
    stateValue (represented B p) n x = x + p (c n) := by
  rw [Protocol.translation]
  simp only [represented,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

end SHIGURE.Universal
