import Formal.SHIGURE.Part7.LocalReconstruction.CoverageEntries
import Formal.SHIGURE.Part7.LocalReconstruction.PrimitiveTables

/-! # The reduction from Chapter 18 items to Construction 22.1

The full graph axioms are tests on the union of the reports. Values of
ordinary operations are redundant there. Quantity values and nullary
constants survive the reduction to the primitive tables, and the full
graph can be reconstructed even at an explicitly undefined input.

## Implementation notes

Construction 22.1 retains the values of quantities and nullary constants. Recording
all other outputs would duplicate entries determined by the functional graphs.
Conversely removing the quantity slots would lose the value data required by the
primitive comparison.
-/

noncomputable section

universe u w

namespace SHIGURE.Reconstruction.Coverage

open Observation

variable {σ : Signature.{u}} {F : Frame σ} {I : Type w}
  (D : Reports I (Item.Answer (F := F)))

/-- The raw graph, including the recorded graph of each quantity. -/
def Graph (o : Operation σ) (x : Assignment F.carrier o.arity.inputs)
    (y : F.carrier o.arity.output) : Prop :=
  Seen D (.graph o x y) ⟨true⟩

/-- Domain bits are recorded independently of graph bits. -/
def Domain (p : σ.Partial) : Set (Assignment F.carrier (σ.partialArity p).inputs) :=
  {x | Seen D (.domain p x) ⟨true⟩}

/-- Equation (1.1) on the complete union and agreement of the optional
value observations with their graphs. There is no Law condition here. -/
structure Structural : Prop where
  total : ∀ f, GraphPresentation.IsTotal (Graph D (.total f))
  partialOp : ∀ p, GraphPresentation.IsPartial (Domain D p) (Graph D (.partialOp p))
  quantity : ∀ q, GraphPresentation.IsTotal (Graph D (.quantity q))
  value : ∀ o x y, Seen D (.output o x) y → Graph D o x y

variable {D}

/-- The three independent structural tests imply uniqueness of output for every kind of
operation. -/
theorem Structural.functional (g : Structural D) (o : Operation σ) :
    Relator.RightUnique (Graph D o) := by
  cases o with
  | total f => exact (g.total f).1
  | quantity q => exact (g.quantity q).1
  | partialOp p => exact (g.partialOp p).1

/-- Recover every value fact from the graph, and conversely. -/
theorem Full.output_iff (h : Full D) (g : Structural D) (o : Operation σ) (x y) :
    Seen D (.output o x) y ↔ Graph D o x y := by
  refine ⟨g.value o x y,fun e => ?_⟩
  have hk : Required D (.output o x) := by
    cases o with
    | total | quantity => trivial
    | partialOp p => exact (g.partialOp p).2.1 _ _ e
  obtain ⟨v,hv⟩ := h.covered _ hk
  exact (g.functional o (g.value _ _ _ hv) e) ▸ hv

/-- The domain together with its values determines the partial graph. -/
theorem Full.partial_iff (h : Full D) (g : Structural D) (p : σ.Partial) (x y) :
    Graph D (.partialOp p) x y ↔
      ∃ hx : x ∈ Domain D p, h.answer (.output (.partialOp p) x) hx = y :=
  ⟨fun e => ⟨(g.partialOp p).2.1 _ _ e,(h.seen_iff _ _ _).mp ((h.output_iff g _ _ _).mpr e)⟩,
    fun ⟨hx,e⟩ => g.value _ _ _ ((h.seen_iff (.output (.partialOp p) x) hx y).mpr e)⟩

/-- A negative domain bit is equivalent to absence of all output reports there. -/
theorem Full.undefined_iff (h : Full D) (g : Structural D) (p : σ.Partial) (x) :
    x ∉ Domain D p ↔ ∀ y, ¬ Seen D (.output (.partialOp p) x) y := by
  simp only [h.output_iff g]
  exact ⟨fun e y hy => e ((g.partialOp p).2.1 _ _ hy),
    fun e hx => (g.partialOp p).2.2 x hx |>.elim (fun y hy => e y hy)⟩

/-- The surviving Chapter 18 item for each Chapter 22 slot. -/
def keep : Slot (σ := σ) F.carrier → Item F
  | .total f x y => .graph (.total f) x y
  | .partialOp p x y => .graph (.partialOp p) x y
  | .domain p x => .domain p x
  | .relation r x => .relation r x
  | .constant f _ x => .output (.total f) x
  | .quantity q x => .output (.quantity q) x

/-- Only the membership bits change representation. -/
def convert : (k : Slot (σ := σ) F.carrier) → (keep (F := F) k).Answer → k.Value
  | .total .., b | .partialOp .., b | .domain .., b | .relation .., b => ⟨b.down = true⟩
  | .constant .., y | .quantity .., y => y

/-- Every primitive slot corresponds to a required Chapter 18 item. -/
theorem kept (D : Reports I (Item.Answer (F := F))) (k : Slot (σ := σ) F.carrier) :
    Required D (keep k) := by
  cases k <;> trivial

namespace Full

variable (h : Full D)

/-- The finite restrictions of the reduced union. -/
def primitive : Primitive (σ := σ) F.carrier :=
  Tables.read fun k => convert k (h.answer (keep k) (kept D k))

/-- Every entry on every finite support is the converted value from an
actual source, and any contributing source gives the same entry. -/
theorem entry (s : Finset (Slot (σ := σ) F.carrier)) (k : Slot (σ := σ) F.carrier)
    (hk : k ∈ s) :
    (∃ i x, D i (keep k) x) ∧
      ∀ i x, D i (keep k) x → h.primitive.entry s k hk = convert k x := by
  obtain ⟨i,hi⟩ := h.reported (keep k) (kept D k)
  exact ⟨⟨i,_,hi⟩,fun j y hy => congrArg (convert k) (h.in_report j _ (kept D k) y hy)⟩

/-- The truth bit stored in the lifted type is uniquely determined by its Boolean projection. -/
private theorem truth (b : ULift.{u} Bool) : b.down = true ↔ b = ⟨true⟩ :=
  ⟨fun e => congrArg ULift.up e,fun e => congrArg ULift.down e⟩

/-- The retained relation table reads the positive membership report. -/
theorem relation_iff (r : σ.Rel) (x) :
    x ∈ Primitive.relation h.primitive r ↔ Seen D (.relation r x) ⟨true⟩ :=
  (truth (h.answer (.relation r x) trivial)).trans (h.seen_iff (.relation r x) trivial ⟨true⟩).symm

/-- Reduction to primitives leaves the independent domain bits unchanged. -/
theorem domain_eq (p : σ.Partial) : Primitive.domain h.primitive p = Domain D p :=
  Set.ext fun x => (truth (h.answer (.domain p x) trivial)).trans (h.seen_iff (.domain p x) trivial ⟨true⟩).symm

/-- The retained constant value occurs in an actual source report.
The equality `hf` is the arity witness required by `Slot.constant`. The reporting
argument itself applies to every total operation because each always has an output. -/
theorem constant (f : σ.Total) (hf : (σ.totalArity f).inputs = []) (x) :
    Seen D (.output (.total f) x) (h.primitive.value (.constant f hf x)) :=
  h.reported (.output (.total f) x) trivial

/-- Every quantity value in the primitive table is supplied by the joined data. -/
theorem quantity (q : σ.Quantity) (x) :
    Seen D (.output (.quantity q) x) (h.primitive.value (.quantity q x)) :=
  h.reported (.output (.quantity q) x) trivial

/-- Recover all the graph bits, including those no longer present as
slots for quantities. -/
theorem graph_eq (g : Structural D) (o : Operation σ) :
    Primitive.graph h.primitive o = Graph D o := by
  funext x y
  apply propext
  cases o with
  | total f =>
    exact (truth (h.answer (.graph (.total f) x y) trivial)).trans
      (h.seen_iff (.graph (.total f) x y) trivial ⟨true⟩).symm
  | partialOp p =>
    exact (truth (h.answer (.graph (.partialOp p) x y) trivial)).trans
      (h.seen_iff (.graph (.partialOp p) x y) trivial ⟨true⟩).symm
  | quantity q =>
    exact (h.seen_iff (.output (.quantity q) x) trivial y).symm.trans
      (h.output_iff g _ _ _)

/-- The tests of Proposition 19.14 imply all structural requirements of Construction 22.1. -/
theorem valid (g : Structural D) : Primitive.Valid h.primitive where
  total f := by rw [h.graph_eq g]; exact g.total f
  constant f hf x := by rw [h.graph_eq g]; exact g.value _ _ _ (h.constant f hf x)
  partialOp p := by rw [h.graph_eq g,h.domain_eq]; exact g.partialOp p

end Full

end SHIGURE.Reconstruction.Coverage
