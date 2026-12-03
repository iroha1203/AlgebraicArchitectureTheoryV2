import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTargetTerms
import Formal.SHIGURE.Part1.Pullback

/-! # Finite polynomial contexts as Part I contexts

A translation in Definition 1.9 is typed over lists of sorts. The finite-free
coordinate expressions of Definition 8.5 use dependent functions on finite
index types. The order-preserving correspondence below also applies to
primitive arguments and to the context of each original Law.
-/

universe u v
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

/-- A finite dependent context in its original argument order. -/
def finContext {S : Type u} : {n : ℕ} → (Fin n → S) → List S
  | 0, _ => []
  | _ + 1, Γ => Γ 0 :: finContext (fun i => Γ i.succ)

/-- An occurrence of a variable at its original finite index. -/
def finVar {S : Type u} : {n : ℕ} → (Γ : Fin n → S) → (i : Fin n) → Var (finContext Γ) (Γ i)
  | 0, _, i => i.elim0
  | _ + 1, Γ, i =>
    Fin.cases (motive := fun j => Var (finContext Γ) (Γ j))
      .here (fun j => .there (finVar (fun l => Γ l.succ) j)) i

/-- Convert a dependent finite tuple into a Part I assignment in context order. -/
def finAssignment {S : Type u} {X : S → Type v} :
    {n : ℕ} → (Γ : Fin n → S) → (∀ i, X (Γ i)) → Assignment X (finContext Γ)
  | 0, _, _ => Assignment.empty
  | _ + 1, Γ, x => Assignment.cons (x 0) (finAssignment (fun i => Γ i.succ) (fun i => x i.succ))

/-- Each position of the Part I assignment evaluates to the original argument. -/
@[simp] theorem finAssignment_finVar {S : Type u} {X : S → Type v} :
    ∀ {n : ℕ} (Γ : Fin n → S) (x : ∀ i, X (Γ i)) (i : Fin n),
      finAssignment Γ x (finVar Γ i) = x i
  | 0, _, _, i => i.elim0
  | _ + 1, Γ, x, i => by
    refine Fin.cases (motive := fun j => finAssignment Γ x (finVar Γ j) = x j) ?_ ?_ i
    · simp only [finAssignment, finVar, Fin.cases_zero, Assignment.cons_here]
    · intro j
      simp only [finAssignment, finVar, Fin.cases_succ, Assignment.cons_there]
      exact finAssignment_finVar (fun l => Γ l.succ) (fun l => x l.succ) j

/-- All positions of a Part I assignment are recovered from the finite tuple,
including repeated sorts and the empty context. -/
@[simp] theorem finAssignment_extract {S : Type u} {X : S → Type v} :
    ∀ {n : ℕ} (Γ : Fin n → S) (e : Assignment X (finContext Γ)),
      finAssignment Γ (fun i => e (finVar Γ i)) = e
  | 0, _, e => (Assignment.eq_empty e).symm
  | n + 1, Γ, e => by
    change Assignment.cons (e (finVar Γ 0))
      (finAssignment (fun i => Γ i.succ) (fun i => e (finVar Γ i.succ))) = e
    have tail : (fun i : Fin n => e (finVar Γ i.succ)) =
        fun i => e.tail (finVar (fun l => Γ l.succ) i) := by
      funext i
      simp only [finVar, Fin.cases_succ]
      rfl
    rw [tail, finAssignment_extract]
    exact Assignment.cons_head_tail e

/-- The two presentations of the finite product have mutually inverse maps. -/
def finAssignmentEquiv {S : Type u} {X : S → Type v} {n : ℕ} (Γ : Fin n → S) :
    (∀ i, X (Γ i)) ≃ Assignment X (finContext Γ) :=
  ⟨finAssignment Γ, fun e i => e (finVar Γ i),
    fun x => funext (finAssignment_finVar Γ x), finAssignment_extract Γ⟩

/-- Reindexing the context of a Part I translation preserves the original argument order. -/
theorem finContext_map {S : Type u} {T : Type v} (f : S → T) :
    ∀ {n : ℕ} (Γ : Fin n → S), (finContext Γ).map f = finContext (fun i => f (Γ i))
  | 0, _ => rfl
  | _ + 1, Γ => by
    change f (Γ 0) :: (finContext (fun i => Γ i.succ)).map f =
      f (Γ 0) :: finContext (fun i => f (Γ i.succ))
    rw [finContext_map]


private theorem assignment_cast_cons {S : Type u} {X : S → Type v}
    {Γ Δ : List S} {s : S} (same : Γ = Δ) (y : X s) (e : Assignment X Γ) :
    cast (congrArg (Assignment X) (congrArg (List.cons s) same)) (Assignment.cons y e) =
      Assignment.cons y (cast (congrArg (Assignment X) same) e) := by
  cases same
  rfl

/-- A mapped Part I assignment and its retyped finite tuple read the same
argument at every original position. -/
theorem finContext_map_apply {S T : Type u} {X : T → Type u} (f : S → T) :
    ∀ {n : ℕ} (Γ : Fin n → S) (e : Assignment (fun s => X (f s)) (finContext Γ)) (i : Fin n),
      (cast (congrArg (Assignment X) (finContext_map f Γ)) (e.mapSorts f))
        (finVar (fun j => f (Γ j)) i) = e (finVar Γ i)
  | 0, _, _, i => i.elim0
  | n + 1, Γ, e, i => by
    let Γ' : Fin n → S := fun j => Γ j.succ
    have headTail : (e.mapSorts f) = Assignment.cons e.head (e.tail.mapSorts f) := by
      have h := congrArg (Assignment.mapSorts f) (Assignment.cons_head_tail e)
      simpa only [Assignment.mapSorts_cons] using h.symm
    have context :
        finContext_map f Γ = congrArg (List.cons (f (Γ 0))) (finContext_map f Γ') :=
      Subsingleton.elim _ _
    rw [context, headTail, assignment_cast_cons (finContext_map f Γ') e.head (e.tail.mapSorts f)]
    refine Fin.cases (motive := fun i =>
      (Assignment.cons e.head
        (cast (congrArg (Assignment X) (finContext_map f Γ')) (e.tail.mapSorts f)))
        (finVar (fun j => f (Γ j)) i) = e (finVar Γ i)) ?_ ?_ i
    · simp only [finVar, Fin.cases_zero, Assignment.cons_here]; rfl
    · intro j
      simp only [finVar, Fin.cases_succ, Assignment.cons_there]
      exact finContext_map_apply f Γ' e.tail j

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
