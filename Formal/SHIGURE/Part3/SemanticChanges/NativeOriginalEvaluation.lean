import Formal.SHIGURE.Part3.SemanticChanges.NativeOriginalAlgebra

/-!
# The native original algebra agrees with Part I evaluation

At every generalized input, the application rule first computes the
written operand family, then uses the designated native primitive. Strict
binding and each positive connective agree with the original syntax rules.
The resulting term and formula readings remain valid along an actual
assignment map from the source profile.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm OriginalProgram

variable {T : Theory.{u}} (B : Model T) {Γ : List T.signature.SortType} {s : T.signature.SortType}
variable {X Z : Type u}

/-- The designated native partial span has the original primitive graph on all stage families. -/
theorem actualHead_stageGraph_iff (op : Operation T.signature)
    (x : Z ⟶ Assignment B.obj.carrier op.arity.inputs) (y : Z ⟶ B.obj.carrier op.arity.output) :
    StageGraph (actualHead (rule T) B op).dom (actualHead (rule T) B op).val x y ↔
      ActualPrimitivePredicate.operation (r := rule T) B op x y := by
  cases op with
  | total f =>
    change (∃ k, k ≫ 𝟙 _ = x ∧ k ≫ (rule T).total B f = y) ↔ x ≫ (rule T).total B f = y
    simp
  | quantity q =>
    change (∃ k, k ≫ 𝟙 _ = x ∧ k ≫ (rule T).quantity B q = y) ↔ x ≫ (rule T).quantity B q = y
    simp
  | partialOp p => rfl

/-- The original algebra's term action computes native evaluation on every
family of assignments, including all intermediate partial values. -/
theorem original_term_holds (t : Term T.signature Γ s) :
    ∀ {U : Type u} (x : U ⟶ Assignment B.obj.carrier Γ) (y : U ⟶ B.obj.carrier s),
      ((originalAlgebra B).foldTerm t).holds x y ↔ (termStages B t).holds x y := by
  induction t with
  | var i =>
    intro U x y
    exact ⟨fun h z => congrArg (fun g : U ⟶ _ => g z) h,
      fun h => ConcreteCategory.hom_ext (C := Type u) _ _ h⟩
  | app op args ih =>
    intro U x y
    rw [app_stages_iff]
    constructor
    · rintro ⟨v, hv, hy⟩
      exact ⟨v, fun {a} i => (ih i x _).1 (hv i), (actualHead_stageGraph_iff B op v y).1 hy⟩
    · rintro ⟨v, hv, hy⟩
      exact ⟨v, fun {a} i => (ih i x _).2 (hv i), (actualHead_stageGraph_iff B op v y).2 hy⟩
  | letBind init body hi hb =>
    intro U x y
    rw [let_stages_iff]
    exact exists_congr fun v => and_congr (hi x v) (hb (↾fun z => Assignment.cons (v z) (x z)) y)

/-- A graph atom of the original algebra uses both legs of the native primitive at this assignment. -/
private theorem actualHead_nativeSpan (op : Operation T.signature)
    (x : Assignment B.obj.carrier op.arity.inputs) (y : B.obj.carrier op.arity.output) :
    nativeSpan (actualHead (rule T) B op) x y ↔ B.obj.Graph op x y := by
  cases op with
  | total f =>
    rw [Structure.graph_total_iff]
    change (∃ v, v = x ∧ B.obj.total f v = y) ↔ _
    simp
  | quantity q =>
    rw [Structure.graph_quantity_iff]
    change (∃ v, v = x ∧ B.obj.quantity q v = y) ↔ _
    simp
  | partialOp p =>
    rw [Structure.graph_partial_iff]
    constructor
    · rintro ⟨v, rfl, rfl⟩
      exact ⟨v.property, rfl⟩
    · rintro ⟨hv, hy⟩
      exact ⟨⟨x,hv⟩, rfl, hy⟩

/-- The range of the native predicate inclusion is its original satisfaction set. -/
private theorem mem_nativeRange {A : Type u} (p : Set A) (x : A) :
    x ∈ Set.range (predicateMono p).arrow ↔ x ∈ p :=
  ⟨fun ⟨v,h⟩ => h ▸ v.property, fun h => ⟨⟨x,h⟩, rfl⟩⟩

/-- All four original atoms use the native occurrences, named subobjects and primitive graph. -/
private theorem original_atom_holds (a : Atomic T.signature Γ) (x : Assignment B.obj.carrier Γ) :
    Set.Mem ((originalAlgebra B).foldAtom a) x ↔ a.Holds B.obj x := by
  cases a with
  | eq => rfl
  | rel r pos => exact mem_nativeRange (B.obj.relation r) _
  | domain p pos => exact mem_nativeRange (B.obj.partialDomain p) _
  | graph op pos out => exact actualHead_nativeSpan B op _ _

/-- Native positive logic has the original satisfaction set, including the choice
of disjunct and the bound witness at each individual assignment. -/
theorem original_formula_holds (p : Formula T.signature Γ) :
    ∀ x : Assignment B.obj.carrier Γ, Set.Mem ((originalAlgebra B).foldFormula p) x ↔ p.Holds B.obj x := by
  induction p with
  | atom a => exact original_atom_holds B a
  | truth => intro x; rfl
  | falsehood => intro x; rfl
  | conj p q hp hq => intro x; exact and_congr (hp x) (hq x)
  | disj p q hp hq => intro x; exact or_congr (hp x) (hq x)
  | ex p hp => intro x; exact exists_congr fun v => hp (Assignment.cons v x)

/-- The selected term on this actual input is its original Part I stage graph. -/
theorem original_readTerm {word : orderedCarrierWord (rule T) (Γ.map B.obj.carrier) ⟶ X}
    {epi : Epi word} (c : OriginalContext B Γ X word) (t : Term T.signature Γ s) :
    (originalAlgebra B).readTerm (epi := epi) c t = some (termAlong B c.assignment t) := by
  change some (onAssignments c.assignment ((originalAlgebra B).foldTerm t)) = _
  apply congrArg some
  have extensional {p q : StageValue X (B.obj.carrier s)} (h : @p.holds = @q.holds) : p = q := by
    cases p
    cases q
    cases h
    rfl
  apply extensional
  funext U x y
  exact propext (original_term_holds B t (x ≫ c.assignment) y)

/-- Every generalized input satisfies the selected positive formula exactly
when each of its actual assignments satisfies the original formula. -/
theorem original_readFormula {word : orderedCarrierWord (rule T) (Γ.map B.obj.carrier) ⟶ X}
    {epi : Epi word} (c : OriginalContext B Γ X word) (p : Formula T.signature Γ) :
    (originalAlgebra B).readFormula (epi := epi) c p = some (formulaAlong B c.assignment p) := by
  change some (onFamilies c.assignment ((originalAlgebra B).foldFormula p)) = _
  apply congrArg some
  apply Sieve.ext
  intro U x
  exact forall_congr' fun z => original_formula_holds B p (c.assignment (x z))

end SHIGURE.SemanticChanges.NativeCartesian
