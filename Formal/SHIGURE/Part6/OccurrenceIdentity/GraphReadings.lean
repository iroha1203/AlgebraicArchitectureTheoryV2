import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientModel

/-! # Equality and graph observations in Theorem 17.6

## Implementation notes

The two optional observations live in the basic readings of Setting 17.5.
They refer only to the original structure. In particular, reading a graph
does not add any negative records. We compare the Chapter 1 quotient graph
with the image of the positive table before proving reflection. For the
separate assertion about explicit negative rows we use Definition 17.1
directly, since Setting 17.5 leaves the negative graph empty.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {A : Structure σ} {θ : ∀ s, Setoid (A.carrier s)}

namespace Complete

variable {D : Complete A}

/-- The two coordinate readings of occurrence equality in Theorem 17.6. -/
def EqRead (D : Complete A) (s : σ.SortType) : Prop :=
  ∀ a : A.carrier s, D.extra s _ (fun x => truth.{u} (x = a)) ∧
    D.extra s _ (fun x => truth.{u} (a = x))

/-- Theorem 17.6 allows each coordinate of a graph row to vary, including its output. -/
def GraphRead (D : Complete A) (op : Operation σ) : Prop :=
  ∀ s (k : Hole A.carrier (Table.graph op).context s),
    D.extra s _ (fun x => truth.{u} (A.Graph op (k.fill x).tail (k.fill x).head))

/-- Retaining all extra evaluations supplies both kinds of readings in Theorem 17.6. -/
theorem all_readings (D : Complete A) :
    let F := { D with extra := fun _ _ _ => True }
    (∀ s, F.EqRead s) ∧ (∀ op, F.GraphRead op) :=
  ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ => trivial⟩

/-- With no extra evaluations an occurrence witnesses a missing equality reading. -/
theorem not_eqRead_empty (D : Complete A) {s} (x : A.carrier s) :
    ¬ EqRead { D with extra := fun _ _ _ => False } s :=
  fun h => (h x).1

/-- Even an undefined input gives a graph reading at the output position. -/
theorem not_graphRead_empty (D : Complete A) (op : Operation σ)
    (xs : Assignment A.carrier op.arity.inputs) :
    ¬ GraphRead { D with extra := fun _ _ _ => False } op :=
  fun h => h _ (.first xs)

/-- API for graph readings. Coordinate replacement applies to the whole graph table. -/
theorem agreement_graph_iff (op : Operation σ) (hr : D.GraphRead op)
    {x y : Assignment A.carrier (Table.graph op).context}
    (h : Related D.vocabulary.agreement x y) :
    A.Graph op x.tail x.head ↔ A.Graph op y.tail y.head :=
  (truth_eq_iff.{u} _ _).mp (D.agreement_eval
    (fun z => truth.{u} (A.Graph op z.tail z.head)) (fun s k => .extra (hr s k)) h)

variable (h : D.vocabulary.Sound D.system θ)

include h

/-- Theorem 17.6, equality with the first occurrence distinguishes it from every other one. -/
theorem quotient_injective (s : σ.SortType) (hr : D.EqRead s) :
    Function.Injective (Quotient.mk (θ s)) := by
  intro x y hxy
  have ha := (h.bounds s x y).2 (Quotient.exact hxy)
  have he := (D.agreement_iff s x y).mp ha _ _ (.extra (hr x).2)
  exact (truth_eq_iff.{u} (x = x) (x = y)).mp he |>.mp rfl

/-- Theorem 17.6, the actual quotient graph is the image of the positive rows.
This comparison requires no extra graph observations. -/
theorem quotient_graph_iff_imageRows (op : Operation σ)
    (z : Assignment (quotientModel A θ).carrier (Table.graph op).context) :
    (quotientModel A θ).Graph op z.tail z.head ↔ z ∈ D.system.imageRows θ true (.graph op) := by
  constructor
  · intro hz
    obtain ⟨y, hy, he⟩ : ∃ y, A.Graph op (liftTuple θ z.tail) y ∧
        Quotient.mk (θ op.arity.output) y = z.head := by
      cases op with
      | total f =>
        exact ⟨_, (A.graph_total_iff _ _ _).mpr rfl,
          ((quotientModel A θ).graph_total_iff f _ _).mp hz⟩
      | quantity q =>
        exact ⟨_, (A.graph_quantity_iff _ _ _).mpr rfl,
          ((quotientModel A θ).graph_quantity_iff q _ _).mp hz⟩
      | partialOp p =>
        obtain ⟨hd, he⟩ := hz
        exact ⟨_, ⟨hd, rfl⟩, he⟩
    refine ⟨.cons y (liftTuple θ z.tail), ⟨rfl, hy⟩, ?_⟩
    apply Assignment.ext
    intro s i
    cases i with
    | here => exact he
    | there j => exact Quotient.out_eq (z.tail j)
  · rintro ⟨x, hx, rfl⟩
    exact (quotientMap h).map_graph op x.tail x.head hx.2

/-- Theorem 17.6, reading graph membership at every position lets a sound
quotient reflect membership even when other occurrences can be identified. -/
theorem quotient_graph_iff (op : Operation σ) (hr : D.GraphRead op)
    (xs : Assignment A.carrier op.arity.inputs) (y : A.carrier op.arity.output) :
    (quotientModel A θ).Graph op (project θ xs) (Quotient.mk (θ op.arity.output) y) ↔
      A.Graph op xs y := by
  refine ⟨fun hg => ?_, (quotientMap h).map_graph op xs y⟩
  have hm := (quotient_graph_iff_imageRows h op (project θ (.cons y xs))).mp hg
  obtain ⟨x, hx, hxy⟩ := (D.system.project_mem_imageRows_iff θ true (.graph op) _).mp hm
  exact (agreement_graph_iff op hr (x := x) (y := .cons y xs)
    (fun s i => (h.bounds s _ _).2 (hxy i))).mp hx.2

end Complete

/-- Supplement (c) to Theorem 17.6. When the full complement of an operation
graph is negative, separation forces the class of each image point to be a singleton. -/
theorem System.output_eq_of_graph_complement (P : System (σ := σ) A.carrier)
    (op : Operation σ)
    (hpos : ∀ x, x ∈ P.rows true (.graph op) ↔ A.Graph op x.tail x.head)
    (hneg : P.rows false (.graph op) = (P.rows true (.graph op))ᶜ)
    (h : P.Separated θ) (xs : Assignment A.carrier op.arity.inputs)
    {y y' : A.carrier op.arity.output} (hy : A.Graph op xs y)
    (hr : (θ op.arity.output).r y y') : y = y' := by
  by_contra hne
  have hfalse : Assignment.cons y' xs ∈ P.rows false (.graph op) := by
    rw [hneg]
    exact fun hm => hne (A.graph_rightUnique op hy ((hpos _).mp hm))
  apply ((P.separated_iff_compatible θ).mp h).2 (.graph op) (.cons y xs) (.cons y' xs)
    ((hpos _).mpr hy) hfalse
  intro s i
  cases i with
  | here => exact hr
  | there j => exact (θ _).refl (xs j)

end SHIGURE.Occurrence
