import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryFacts

/-! # Finite evidence for atoms in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}
  {Γ : List sig.SortType}

/-- Preserve just the answers used in a positive verification. -/
def Keeps (R T : Facts (sig := sig) X) (S : Set (Input (sig := sig) X)) : Prop :=
  ∀ k ∈ S, ∀ x, R k x → T k x

/-- A single atomic test uses at most one answer, without an assumption
that all the input tuples form a finite type. -/
theorem atom_support (R : Facts (sig := sig) X) (e : Assignment X Γ)
    (a : Atomic sig Γ) (h : atom R e a) :
    ∃ S, Set.Finite S ∧ ∀ T, Keeps R T S → atom T e a := by
  cases a with
  | eq x y => exact ⟨∅, Set.finite_empty,fun _ _ => h⟩
  | rel r v =>
    exact ⟨{.relation r (e.pull v)},Set.finite_singleton _,fun _ k => k (.relation r (e.pull v)) rfl ⟨True⟩ h⟩
  | domain p v =>
    obtain ⟨y,hy⟩ := h
    exact ⟨{.partialOp p (e.pull v)},Set.finite_singleton _,fun _ k => ⟨y,k _ rfl _ hy⟩⟩
  | graph op v y =>
    cases op with
    | total f =>
      exact ⟨{.total f (e.pull v)},Set.finite_singleton _,fun _ k => k (.total f (e.pull v)) rfl (e y) h⟩
    | partialOp p =>
      exact ⟨{.partialOp p (e.pull v)},Set.finite_singleton _,fun _ k => k (.partialOp p (e.pull v)) rfl (Part.some (e y)) h⟩
    | quantity q =>
      exact ⟨{.quantity q (e.pull v)},Set.finite_singleton _,fun _ k => k (.quantity q (e.pull v)) rfl (e y) h⟩

end SHIGURE.Queries
