import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRecords
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMap

/-! # Images of all states along solution diagrams in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
variable {I : Type w} [Preorder I] {F : Iᵒᵖ ⥤ Type t} [Nonempty I] [IsDirectedOrder I]
  [∀ i, Nonempty (F.obj i)] [∀ i, Finite (F.obj i)]
  {sig : Signature.{u}} {A B : Structure sig} {S : I → Set (State A)}
  (r : Records F (Target (A := A) B) S) (cov : ∀ k, ∃ i, k ∈ S i)

include cov in
/-- The same compactness theorem also realizes sheets of images
between fixed endpoints, which may themselves be recovered models. -/
theorem Records.map (tests : ∀ x : F.sections, Checks (r.sheet x)) :
    ∃ x : F.sections, ∃! f : StructureMap A B,
      ∀ i k (p : k ∈ S i), f.onSort k.1 k.2 = r.sheet x i k p := by
  obtain ⟨x⟩ := (compatible F).to_subtype
  exact ⟨x,unique_arrow cov (r.sheet x) (r.agree x) (tests x)⟩

end SHIGURE.Solutions
