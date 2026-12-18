import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionEndpoint
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionArrow

/-! # Both endpoints and the arrow from the same choice in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
variable {I : Type w} [Category.{z} I] {F : Iᵒᵖ ⥤ Type t}
  {T : Theory.{u}} {X Y : T.signature.SortType → Type u}

variable [IsFiltered I] [∀ i, Nonempty (F.obj i)] [∀ i, Finite (F.obj i)]
  (A : Endpoint F T X) (B : Endpoint F T Y)
  {S : I → Set (Σ s, X s)}
  (r : Records F (fun k : Σ s, X s => Y k.1) S) (cov : ∀ k, ∃ i, k ∈ S i)

include cov in
/-- Select only once. The resulting arrow connects the two models
constructed from the same local solutions as its state images. -/
theorem together
    (tests : ∀ x : F.sections, Checks (A := (A.build x).obj) (B := (B.build x).obj)
      (r.sheet x)) :
    ∃ x : F.sections,
      (∀ i k (p : k ∈ A.keys i), read (A.build x).obj k = A.answers.sheet x i k p) ∧
      (∀ i k (p : k ∈ B.keys i), read (B.build x).obj k = B.answers.sheet x i k p) ∧
      ∃! f : StructureMap (A.build x).obj (B.build x).obj,
        ∀ i k (p : k ∈ S i), f.onSort k.1 k.2 = r.sheet x i k p := by
  obtain ⟨x⟩ := (compatible F).to_subtype
  exact ⟨x,A.realizes x,B.realizes x,unique_arrow (A := (A.build x).obj)
    (B := (B.build x).obj) (S := S) cov (r.sheet x) (r.agree x) (tests x)⟩

end SHIGURE.Solutions
