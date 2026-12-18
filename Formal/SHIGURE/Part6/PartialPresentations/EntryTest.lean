import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion

/-! # Testing one record of a partial presentation (Theorem 18.3)

## Implementation notes

Definition 18.1 interprets every slot reference in the same world. We test its
read value directly, avoiding enumeration of slot assignments inside a record
check. The effective carrier equalities of Theorem 18.3 suffice for one check.
The optional table decides partial graphs even when the output sort is empty.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}} {F : Frame σ}

/-- Graph test for Theorem 18.3. The Part 1 graph laws reduce the two total
cases to carrier equality and `World.graph_partial` tests for a defined value. -/
def World.decideGraph [∀ s, DecidableEq (F.carrier s)] (w : World F) (e : Operation σ)
    (x : Assignment F.carrier e.arity.inputs) (y : F.carrier e.arity.output) :
    Decidable (w.model.Graph e x y) := by
  cases e with
  | total f =>
    exact decidable_of_iff (w.total f x = y) (w.model.graph_total_iff f x y).symm
  | partialOp p =>
    exact decidable_of_iff (w.partialOp p x = some y) (w.graph_partial p x y).symm
  | quantity q =>
    exact decidable_of_iff (w.quantity q x = y) (w.model.graph_quantity_iff q x y).symm

namespace Entry

variable (w : World F)

/-- Definition 18.1 treats a specified output as positive graph data, including
when its source is a shared name. -/
theorem matches_output_iff (e : Operation σ) (x y) :
    Matches w (.output e x y) ↔ w.model.Graph e x (y.read w) := Iff.rfl

/-- Reduce a relation record of Definition 18.1 to equality with its table bit. -/
theorem matches_relation_iff (r : σ.Rel) (x) (b : Flag F) :
    Matches w (.relation r x b) ↔ w.relation r x = (b.read w).down :=
  Bool.eq_iff_iff.symm

/-- A domain record of Definition 18.1 checks just the presence bit, so even
an empty output carrier requires no default value. -/
theorem matches_domain_iff (p : σ.Partial) (x) (b : Flag F) :
    Matches w (.domain p x b) ↔ (w.partialOp p x).isSome = (b.read w).down :=
  Bool.eq_iff_iff.symm

/-- The graph flag of Definition 18.1 can require either membership or absence
of this particular input-output pair. -/
theorem matches_graph_iff (e : Operation σ) (x y) (b : Flag F) :
    Matches w (.graph e x y b) ↔ (w.model.Graph e x y ↔ (b.read w).down = true) := Iff.rfl

/-- The single-record step of Theorem 18.3 returns a proof of agreement or a
refutation, using decidable carrier equality for the two kinds of graph test. -/
def decideMatches [∀ s, DecidableEq (F.carrier s)] (w : World F) (e : Entry F) :
    Decidable (Matches w e) := by
  cases e with
  | output op x y =>
    letI := w.decideGraph op x (y.read w)
    exact decidable_of_iff _ (matches_output_iff w op x y).symm
  | relation r x b =>
    exact decidable_of_iff _ (matches_relation_iff w r x b).symm
  | domain p x b =>
    exact decidable_of_iff _ (matches_domain_iff w p x b).symm
  | graph op x y b =>
    letI := w.decideGraph op x y
    exact decidable_of_iff _ (matches_graph_iff w op x y b).symm

end Entry
end SHIGURE.Observation
