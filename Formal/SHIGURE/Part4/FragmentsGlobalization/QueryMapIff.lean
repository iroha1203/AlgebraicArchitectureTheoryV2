import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryCut

/-! # Complete test of preservation from records in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {A B : Structure sig}
variable {I : Type v} {S : I → Set (State A)}
  (cov : ∀ k, ∃ i, k ∈ S i) (g : ∀ i, Images B (S i))
  (agree : ∀ i j k (p : k ∈ S i) (q : k ∈ S j), g i k p = g j k q)

/-- A restriction obtained from all the recorded values agrees with
the recorded sheet on the nose. -/
theorem cut_eq (f : StructureMap A B)
    (h : ∀ i k (p : k ∈ S i), f.onSort k.1 k.2 = g i k p) :
    (fun i => cutImages f (S i)) = g := by
  funext i k p
  exact h i k p

include agree in
/-- Under finite coverage the local tests characterize exactly the
sheets admitting a global structure map. -/
theorem checks_iff (hc : ∀ D : Set (State A), D.Finite → ∃ i, D ⊆ S i) :
    Checks g ↔
      ∃! f : StructureMap A B, ∀ i k (p : k ∈ S i), f.onSort k.1 k.2 = g i k p := by
  have covered (k : State A) : ∃ i, k ∈ S i := by
    obtain ⟨i,b⟩ := hc {k} (Set.finite_singleton _)
    exact ⟨i,b rfl⟩
  refine ⟨unique_arrow covered g agree,?_⟩
  rintro ⟨f,h,_⟩
  exact (cut_eq g f h) ▸ checks_cut f hc

end SHIGURE.Queries
