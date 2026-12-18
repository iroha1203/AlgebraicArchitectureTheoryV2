import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryFacts

/-! # Exhaustive query records and satisfaction in Section 13.1

The comparison uses the original assignment throughout. In particular,
the domain atom asks whether the recorded partial value has an output.
-/

namespace SHIGURE.Queries

universe u

variable {sig : Signature.{u}} {Γ : List sig.SortType}

/-- Atomic case of the Section 13.1 comparison for `atom`. Reading a structure
supplies both the domain and the graph of each partial operation. -/
theorem atom_iff (A : Structure sig) (φ : Atomic sig Γ) (e : Assignment A.carrier Γ) :
    atom (all (read A)) e φ ↔ φ.Holds A e := by
  cases φ with
  | eq x y => rfl
  | rel r v =>
    change (ULift.up (e.pull v ∈ A.relation r) : ULift.{u} Prop) = ULift.up True ↔
      e.pull v ∈ A.relation r
    simp only [ULift.up.injEq, eq_iff_iff, iff_true]
  | domain p v =>
    let z := A.applyOp (.partialOp p) (e.pull v)
    change (∃ y, z = Part.some y) ↔ z.Dom
    rw [Part.dom_iff_mem]
    exact exists_congr fun _ => Part.eq_some_iff
  | graph op v y =>
    cases op with
    | total f => exact (A.graph_total_iff f (e.pull v) (e y)).symm
    | partialOp p => exact Part.eq_some_iff (o := A.applyOp (.partialOp p) (e.pull v)) (a := e y)
    | quantity q => exact (A.graph_quantity_iff q (e.pull v) (e y)).symm

/-- Section 13.1 comparison for `verified` on the full table of a structure.
The fixed carriers give the same witnesses as in Definition 1.4. -/
theorem verified_iff (A : Structure sig) (φ : Formula sig Γ) (e : Assignment A.carrier Γ) :
    verified (all (read A)) φ e ↔ φ.Holds A e := by
  induction φ with
  | atom a => exact atom_iff A a e
  | truth => rfl
  | falsehood => rfl
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | disj p q hp hq => exact or_congr (hp e) (hq e)
  | ex p hp => exact exists_congr fun x => hp (Assignment.cons x e)

end SHIGURE.Queries
