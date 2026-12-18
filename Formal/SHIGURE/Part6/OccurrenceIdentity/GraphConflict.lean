import Formal.SHIGURE.Part6.OccurrenceIdentity.CompleteRecords

/-! # Identity operation with and without negative graph rows (§17.2)

Adding the complement of the graph defeats the sufficiency of (17.4) even though every generated
reading is constant. The same vocabulary is used in both tests.
-/

namespace SHIGURE.Occurrence.GraphConflict

/-- One sort and one total unary operation, as in the second example after Theorem 17.6. -/
abbrev sig : Signature where
  SortType := Unit
  Total := Unit
  Partial := Empty
  Quantity := Empty
  Rel := Empty
  totalArity := fun _ => ⟨[()], ()⟩
  partialArity := Empty.elim
  quantityArity := Empty.elim
  relInputs := Empty.elim

/-- The actual identity operation on the two occurrences. -/
abbrev model : Structure sig where
  carrier := fun _ => Bool
  total := fun _ x => x.head
  relation := fun r => nomatch r
  partialDomain := fun p => nomatch p
  partialValue := fun p => nomatch p
  quantity := fun q => nomatch q

/-- Only constant evaluations are retained. -/
def data : Complete model where
  fixed := ∅
  quantity_fixed := fun q => nomatch q
  request := fun _ x y => x = false ∧ y = true
  extra := fun _ _ f => ∀ x y, f x = f y

/-- The generated contexts are constant because the only substitution is total. -/
theorem constant {s Z f} (h : Generated data s Z f) (x y : model.carrier s) :
    f x = f y := by
  induction h with
  | domain p => nomatch p
  | relation r => nomatch r
  | quantity q => nomatch q
  | fixed h => exact False.elim h
  | extra h => exact h x y
  | substOp e _ _ ih =>
    cases e with
    | total g => simp only [Structure.applyOp, Part.bind_some]; exact ih _ _
    | quantity q => nomatch q
    | partialOp p => nomatch p

/-- The universal family of §17.2. -/
def allPairs (s : sig.SortType) : Setoid (model.carrier s) :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩

/-- Without negative rows the one-point identification satisfies all of Definition 17.4. -/
theorem sound : data.vocabulary.Sound data.system allPairs := by
  refine ⟨⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    (data.system.separated_iff_compatible allPairs).mpr ⟨fun _ h => False.elim h, ?_⟩⟩,
    ?_, ?_⟩
  · intro t x y _ hy
    cases t with
    | domain p => nomatch p
    | relation r => nomatch r
    | graph e => exact Bool.noConfusion hy.1
  · intro Γ Q h
    cases h with
    | domain p => nomatch p
    | relation r => nomatch r
  · intro s c h
    exact (c.descends_iff (h.2 _)).mpr fun x y _ => constant h.1 x y

/-- The same records with every off-diagonal pair explicitly absent. -/
def negative : System (σ := sig) model.carrier where
  fixed := data.fixed
  request := data.request
  rows b
    | .graph (.total _) => fun x => (b = true ↔ x.head = x.tail.head)
    | .graph (.partialOp p) | .domain p => nomatch p
    | .graph (.quantity q) => nomatch q
    | .relation r => nomatch r
  output_domain := fun p => nomatch p

/-- Equation (17.4) still holds even with the stronger negative information. -/
theorem agreement_all (s) (x y : model.carrier s) :
    (data.vocabulary.agreement s).r x y :=
  (data.agreement_iff s x y).mpr fun _ _ h => constant h x y

/-- The request alone already generates all pairs, giving the two universal
relations in the example following Theorem 17.6. -/
theorem closure_all (x y : model.carrier ()) :
    (negative.closure ()).r x y ↔ (data.vocabulary.agreement ()).r x y := by
  have h := negative.closure_extends () false true ⟨rfl, rfl⟩
  apply iff_of_true _ (agreement_all () x y)
  cases x <;> cases y
  · exact (negative.closure ()).refl _
  · exact h
  · exact (negative.closure ()).symm h
  · exact (negative.closure ()).refl _

/-- No identification can now satisfy the first condition of Definition 17.4. -/
theorem no_sound (θ) : ¬ data.vocabulary.Sound negative θ := by
  intro h
  have hxy := h.1.1 () false true ⟨rfl, rfl⟩
  apply ((negative.separated_iff_compatible θ).mp h.1.2.2).2 (.graph (.total ()))
    (.cons false (.cons false .empty)) (.cons true (.cons false .empty))
    (iff_of_true rfl rfl) (iff_of_false Bool.false_ne_true (Ne.symm Bool.false_ne_true))
  intro s i
  cases i with
  | here => exact hxy
  | there j =>
    cases j with
    | here => exact (θ _).refl _
    | there k => nomatch k

end SHIGURE.Occurrence.GraphConflict
