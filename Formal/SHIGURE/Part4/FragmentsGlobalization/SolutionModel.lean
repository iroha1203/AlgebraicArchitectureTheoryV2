import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRecords
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryModel

/-! # Global solutions on fixed carriers in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
variable {I : Type w} [Preorder I] {F : Iᵒᵖ ⥤ Type t} [Nonempty I] [IsDirectedOrder I]
  [∀ i, Nonempty (F.obj i)] [∀ i, Finite (F.obj i)]
  {T : Theory.{u}} {X : T.signature.SortType → Type u}
  {S : I → Set (Input (sig := T.signature) X)}
  (r : Records F Answer S) (cov : ∀ k, ∃ i, k ∈ S i)

include cov in
/-- If all coherent readings pass the finite evidence tests, some
section gives a model realizing every one of its recorded answers. -/
theorem Records.model
    (tests : ∀ x : F.sections, ∀ l (e : Assignment X (T.law l).context) i,
      verified (supplied (r.sheet x i)) (T.law l).input e →
      ∃ j, i ≤ j ∧ verified (supplied (r.sheet x j)) (T.law l).conclusion e) :
    ∃ x : F.sections, ∃ A : Model T, ∃ h : A.obj.carrier = X,
      ∀ i k (p : k ∈ S i),
        (h ▸ read A.obj : Table (sig := T.signature) X) k = r.sheet x i k p := by
  obtain ⟨x⟩ := (compatible F).to_subtype
  refine ⟨x,modelOfTests T cov (r.sheet x) exists_ge_ge r.inc (r.stable x)
    (tests x),rfl,?_⟩
  exact realize_at cov (r.sheet x) (r.agree x)

end SHIGURE.Solutions
