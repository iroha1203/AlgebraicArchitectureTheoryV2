import Formal.SHIGURE.Part1.Models

/-! # Appendix E.5: two named points and the Law identifying them

## Implementation notes

Use two nullary operations and the equality of their closed terms in the original
syntax of Appendix E.5. Equality of the observed carrier sizes alone could not
distinguish the reducts. The two-element examples keep the same carrier while changing
only the assigned constants.
-/

namespace SHIGURE.CommonExtension

open CategoryTheory

/-- The ordinary operations are the constants `c` and `d`, named by `false` and `true`. -/
def signature : Signature.{0} where
  SortType := Unit
  Total := Bool
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Both feet of the cospan will be this theory, with no required Laws. -/
def base : Theory.{0} := ⟨signature, Empty, fun i => nomatch i⟩

/-- The closed term for one of the two specified points. -/
def point (b : Bool) : Term signature [] () :=
  .app (sig := signature) (.total b) (@Term.argsNil signature [])

/-- The sole new Law, in the original syntax. -/
def coincide : Law signature := Law.equality (point false) (point true)

/-- No symbol changes when the equation is imposed. -/
def extension : LawExtension base := ⟨Unit, fun _ => coincide, fun i => nomatch i⟩

/-- Every pair of elements gives a model on the two-point carrier. -/
def pointed (c d : Bool) : Model base :=
  ⟨{ carrier := fun _ => Bool
     total := fun b _ => cond b d c
     relation := fun r => nomatch r
     partialDomain := fun p => nomatch p
     partialValue := fun p => nomatch p
     quantity := fun q => nomatch q }, fun i => nomatch i⟩

/-- The two named elements are distinct. -/
def separate : Model base := pointed false true

/-- A positive test on exactly the same carrier. -/
def joined (b : Bool) : Model base := pointed b b

/-- Read a nullary symbol on the unique empty argument tuple. -/
def value (A : Structure signature) (b : Bool) : A.carrier () := A.total b Assignment.empty

/-- The carrier has exactly two elements, independently of the chosen interpretations. -/
def carrierEquiv (c d : Bool) : (pointed c d).obj.carrier () ≃ Bool := Equiv.refl _

/-- Direct evaluation at the two points of the negative test. -/
theorem separate_values : value separate.obj false ≠ value separate.obj true :=
  Bool.false_ne_true

/-- The closed term really evaluates to the displayed entry of the operation table. -/
theorem evaluates_point (A : Structure signature) (b : Bool) (e : Assignment A.carrier []) :
    (point b).Evaluates A e (value A b) := by
  exact (Term.evaluates_app_at (sig := signature) (.total b) (@Term.argsNil signature [])
    A e Assignment.empty (fun i => nomatch i) _).2 ((A.graph_total_iff b _ _).2 rfl)

/-- A concrete positive evaluation in every empty environment. -/
theorem joined_holds (b : Bool) : coincide.Holds (joined b).obj := by
  apply (Law.holds_equality_iff _ _ _).2
  intro e
  exact ⟨b, evaluates_point _ false e, evaluates_point _ true e⟩

/-- The extension itself has two-point models. -/
def lifted (b : Bool) : Model extension.theory := ⟨(joined b).obj, fun _ => joined_holds b⟩

/-- Test the new Law without appealing to any property of the reduct functor. -/
theorem separate_fails : ¬ coincide.Holds separate.obj := by
  intro h
  obtain ⟨y, hc, hd⟩ := (Law.holds_equality_iff _ _ _).1 h Assignment.empty
  exact separate_values
    (((point false).evaluates_unique _ _ (evaluates_point _ false _) hc).trans
      ((point true).evaluates_unique _ _ hd (evaluates_point _ true _)))

/-- The syntactic Law tests equality of the named elements on an arbitrary carrier. -/
theorem coincide_iff (A : Structure signature) :
    coincide.Holds A ↔ value A false = value A true := by
  rw [coincide, Law.holds_equality_iff]
  constructor
  · intro h
    obtain ⟨y, hc, hd⟩ := h Assignment.empty
    exact ((point false).evaluates_unique _ _ (evaluates_point _ false _) hc).trans
      ((point true).evaluates_unique _ _ hd (evaluates_point _ true _))
  · intro h e
    exact ⟨value A true, h ▸ evaluates_point A false e, evaluates_point A true e⟩

/-- Model arrows preserve each of the two specified elements separately. -/
theorem map_value {A B : Model base} (f : A ⟶ B) (b : Bool) :
    f.hom.onSort () (value A.obj b) = value B.obj b := by
  have e := f.hom.total_comm b Assignment.empty
  rw [Assignment.map_empty] at e
  exact e

/-- Exchanging the two carrier elements takes each positive model to the other one. -/
def flip (b : Bool) : joined b ⟶ joined (!b) :=
  ⟨{ onSort := fun _ x => !x
     total_comm := by intro t _; cases t <;> rfl
     relation_mem := fun r => nomatch r
     partial_mem := fun p => nomatch p
     partial_comm := fun p => nomatch p
     quantity_comm := fun q => nomatch q }⟩

/-- A concrete nontrivial identification for fixing a lifted endpoint. -/
def flipIso : joined false ≅ joined true where
  hom := flip false
  inv := flip true
  hom_inv_id := by apply Model.hom_ext; intro s x; cases x <;> rfl
  inv_hom_id := by apply Model.hom_ext; intro s x; cases x <;> rfl

/-- A collapse in the other direction exists, even though no isomorphic lift will exist. -/
def collapse : separate ⟶ joined false :=
  ⟨{ onSort := fun _ _ => false
     total_comm := by intro t _; cases t <;> rfl
     relation_mem := fun r => nomatch r
     partial_mem := fun p => nomatch p
     partial_comm := fun p => nomatch p
     quantity_comm := fun q => nomatch q }⟩

end SHIGURE.CommonExtension
