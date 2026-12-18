import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionModel

/-! # Stagewise sufficient tests for the Law requirement of Theorem 13.3 -/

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
/-- Test each antecedent seen at a stage by checking the conclusion
at a later stage for every solution restricting to that observation.
The hypothesis refers only to local solutions and their transitions. -/
theorem Records.exhaustive
    (test : ∀ l (e : Assignment X (T.law l).context) i (a : F.obj (op i)),
      verified (supplied (r.data i a)) (T.law l).input e →
      ∃ j, ∃ h : i ≤ j, ∀ b : F.obj (op j), F.map (homOfLE h).op b = a →
        verified (supplied (r.data j b)) (T.law l).conclusion e) :
    ∃ x : F.sections, ∃ A : Model T, ∃ h : A.obj.carrier = X,
      ∀ i k (p : k ∈ S i),
        (h ▸ read A.obj : Table (sig := T.signature) X) k = r.sheet x i k p := by
  apply r.model cov
  intro x l e i a
  obtain ⟨j,h,t⟩ := test l e i (x.val (op i)) a
  exact ⟨j,h,t _ (x.property (homOfLE h).op)⟩

end SHIGURE.Solutions
