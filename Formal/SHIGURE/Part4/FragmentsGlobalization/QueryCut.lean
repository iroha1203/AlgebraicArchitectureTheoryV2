import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryCheck

/-! # Reading a structure map on sheets of states in Section 13.1

The input coordinates form a finite set even when the sorts and carriers
are infinite. For an operation, adjoining its output to the input tuple
puts both sides of the preservation equation on a single sheet.
-/

noncomputable section
namespace SHIGURE.Queries
universe u v
variable {sig : Signature.{u}} {A B : Structure sig}

/-- Restrict the sort components of a structure map to the queried states. -/
def cutImages (f : StructureMap A B) (S : Set (State A)) : Images B S :=
  fun k _ => f.onSort k.1 k.2

/-- The position bound used to count the coordinates of a query. -/
private theorem query_position_lt {T : Type u} {Γ : List T} {s : T} (j : Var Γ s) :
    j.position < Γ.length := by
  induction j with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

variable {I : Type v} {S : I → Set (State A)}
  (f : StructureMap A B) (cov : ∀ D : Set (State A), D.Finite → ∃ i, D ⊆ S i)

include cov

/-- Finite coverage also supplies a sheet for the empty input tuple. -/
private theorem cut_tuple {Γ : List sig.SortType} (x : Assignment A.carrier Γ) :
    ∃ i, showsTuple (cutImages f (S i)) x (x.map f.onSort) := by
  letI : Finite (Σ s, Var Γ s) :=
    Finite.of_injective (fun j => (⟨j.2.position, query_position_lt j.2⟩ : Fin Γ.length))
      fun _ _ e => Var.position_injective Γ (congrArg Fin.val e)
  let state : (Σ s, Var Γ s) → State A := fun j => ⟨j.1, x j.2⟩
  obtain ⟨i, hi⟩ := cov _ (Set.finite_univ.image state)
  exact ⟨i, fun s j => ⟨hi ⟨⟨s, j⟩, trivial, rfl⟩, rfl⟩⟩

/-- Applying the tuple lemma to the extended context witnesses the output
on the same sheet as every input coordinate. -/
private theorem cut_tuple_value {Γ : List sig.SortType} (x : Assignment A.carrier Γ)
    {s : sig.SortType} (y : A.carrier s) :
    ∃ i, showsTuple (cutImages f (S i)) x (x.map f.onSort) ∧
      showsValue (cutImages f (S i)) y (f.onSort s y) := by
  obtain ⟨i, h⟩ := cut_tuple f cov (Assignment.cons y x)
  exact ⟨i, fun t j => h t (.there j), h s .here⟩

/-- Section 13.1, restriction of arrows. When each finite set of states
lies on a sheet, the restrictions witness every preservation test,
including domain membership and value preservation for partial operations. -/
theorem checks_cut : Checks (fun i => cutImages f (S i)) where
  total op x := by
    obtain ⟨i, hx, hy⟩ := cut_tuple_value f cov x (A.total op x)
    rw [f.total_comm op x] at hy
    exact ⟨i, x.map f.onSort, hx, hy⟩
  relation r x hr := by
    obtain ⟨i, hx⟩ := cut_tuple f cov x
    exact ⟨i, x.map f.onSort, hx, f.relation_mem r x hr⟩
  partialOp p x := by
    obtain ⟨i, hx, hy⟩ := cut_tuple_value f cov x.val (A.partialValue p x)
    rw [f.partial_comm p x] at hy
    exact ⟨i, ⟨x.val.map f.onSort, f.partial_mem p x.val x.property⟩, hx, hy⟩
  quantity q x := by
    obtain ⟨i, hx, hy⟩ := cut_tuple_value f cov x (A.quantity q x)
    rw [f.quantity_comm q x] at hy
    exact ⟨i, x.map f.onSort, hx, hy⟩

end SHIGURE.Queries
