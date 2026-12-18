import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryJoined
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryCheck

/-! # Recovering a genuine structure map in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {A B : Structure sig}
variable {I : Type v} {S : I → Set (State A)}
  (cov : ∀ k, ∃ i, k ∈ S i) (g : ∀ i, Images B (S i))
  (agree : ∀ i j k (p : k ∈ S i) (q : k ∈ S j), g i k p = g j k q)

/-- The recovered map uses precisely the recorded images at every sort. -/
def arrow (h : Checks g) : StructureMap A B where
  onSort := joined cov g
  total_comm f x := by
    obtain ⟨i,y,e,k⟩ := h.total f x
    rw [joined_tuple cov g agree e]
    exact joined_value cov g agree k
  relation_mem r x hx := by
    obtain ⟨i,y,e,k⟩ := h.relation r x hx
    rw [joined_tuple cov g agree e]
    exact k
  partial_mem p x hx := by
    obtain ⟨i,y,e,_⟩ := h.partialOp p ⟨x,hx⟩
    change (⟨x,hx⟩ : A.partialDomain p).val.map (joined cov g) ∈ B.partialDomain p
    rw [joined_tuple cov g agree e]
    exact y.property
  partial_comm p x := by
    obtain ⟨i,y,e,k⟩ := h.partialOp p x
    exact (joined_value cov g agree k).trans
      (congrArg (B.partialValue p) (Subtype.ext (joined_tuple cov g agree e).symm))
  quantity_comm q x := by
    obtain ⟨i,y,e,k⟩ := h.quantity q x
    rw [joined_tuple cov g agree e]
    exact joined_value cov g agree k

/-- The map agrees with each record at every covered state. -/
theorem arrow_at (h : Checks g) (i : I) (k : State A) (p : k ∈ S i) :
    (arrow cov g agree h).onSort k.1 k.2 = g i k p := merge_at cov g agree i k p

include cov agree in
/-- A solution has no freedom at the unobserved coordinates because
every state has an image on at least one sheet. -/
theorem unique_arrow (h : Checks g) :
    ∃! f : StructureMap A B, ∀ i k (p : k ∈ S i), f.onSort k.1 k.2 = g i k p := by
  refine ⟨arrow cov g agree h,arrow_at cov g agree h,fun f hf => ?_⟩
  apply StructureMap.ext
  intro s x
  obtain ⟨i,p⟩ := cov ⟨s,x⟩
  exact (hf i ⟨s,x⟩ p).trans (arrow_at cov g agree h i ⟨s,x⟩ p).symm

end SHIGURE.Queries
