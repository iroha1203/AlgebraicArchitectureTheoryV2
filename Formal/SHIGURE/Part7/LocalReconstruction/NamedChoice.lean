import Formal.SHIGURE.Part7.LocalReconstruction.ExpandedSignatures
import Formal.SHIGURE.Part7.LocalReconstruction.GraphExamples

/-! # Naming an existential witness changes the comparison problem

## Implementation notes

The fixed value sort in this example is also the state sort. The unary
observation is identity and the predicate being witnessed is the original
relation from the two-point example. Reading only the truth of the
existential would fail to distinguish the two choices.
-/

namespace SHIGURE.Reconstruction.ChoiceExample

open CategoryTheory GraphExamples

/-- One sort before adding any of the observations or parameters. -/
def bare : Signature where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Use that same sort as the prescribed value sort. -/
def inclusion : Subsignature bare signature :=
  ⟨{ onSort := id
     onTotal := Empty.elim
     onRel := Empty.elim
     onPartial := Empty.elim
     onQuantity := Empty.elim
     totalArity := fun i => nomatch i
     relInputs := fun i => nomatch i
     partialArity := fun i => nomatch i
     quantityArity := fun i => nomatch i },
    fun _ _ e => e, (fun i _ _ => nomatch i), (fun i _ _ => nomatch i),
    (fun i _ _ => nomatch i), (fun i _ _ => nomatch i)⟩

/-- The added sequent has no chosen witness in its syntax. -/
def existence : Law signature :=
  ⟨[], .truth, .ex (s := ()) (.atom (.rel () (fun i => i)))⟩

/-- In the expansion the nullary quantity is available to name the choice. -/
def augmented : Expansion bare.emptyTheory :=
  ⟨signature, inclusion, Unit, fun _ => existence⟩

/-- The alternative choices change only the marked quantity. -/
def marked (b : Bool) : Structure signature := { data true with quantity := fun _ _ => b }

/-- Both witnesses really satisfy the relation and both structures satisfy the same Law. -/
theorem witness (b : Bool) :
    Assignment.cons b Assignment.empty ∈ (marked b).relation () ∧ existence.Holds (marked b) :=
  ⟨.inl rfl, fun _ _ => ⟨b, Or.inl rfl⟩⟩

/-- The fixed structure records the prescribed carrier. -/
def values : Structure bare := inclusion.val.restrict (data true)

/-- Expansion with either witness is an object of the actual fixed model category. -/
def candidate (b : Bool) : FixedModel augmented.theory inclusion values :=
  ⟨⟨marked b, fun n => match n with
    | .inl i => nomatch i
    | .inr _ => (witness b).2⟩, Structure.ext rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        (heq_of_eq (funext fun q => nomatch q))⟩

/-- Forgetting the added declarations yields literally identical old structures. -/
theorem same_reduct :
    (augmented.forget.obj (candidate false).model).obj =
      (augmented.forget.obj (candidate true).model).obj := by
  rw [Expansion.forget_obj, Expansion.forget_obj]
  exact (candidate false).fixed.trans (candidate true).fixed.symm

/-- The observation is the original unary operation with its output in the fixed sort. -/
theorem observed (b : Bool) (x : Bool) :
    Primitive.graph (Fixed.read (candidate b)).ambient.tables (.total ())
      (Assignment.cons x Assignment.empty) x :=
  ((marked b).graph_total_iff _ _ _).mpr rfl

/-- A legitimate comparison has exactly the diagonal at this fixed sort. -/
theorem diagonal_test (b : Bool) :
    (Fixed.readHom (𝟙 (candidate b))).arrow.table.graph () false false ∧
    ¬ (Fixed.readHom (𝟙 (candidate b))).arrow.table.graph () false true :=
  ⟨rfl, Bool.false_ne_true⟩

/-- A local comparison fixing the value sort cannot change the selected witness. -/
theorem no_switch : ¬ Nonempty (Fixed.read (candidate false) ⟶ Fixed.read (candidate true)) := by
  rintro ⟨f⟩
  have h : f.arrow.table.apply () false = true :=
    Fixed.named_choice f () rfl Assignment.empty Assignment.empty
  exact Bool.false_ne_true ((f.fixes () false).symm.trans h)

/-- Equation (22.2) reflects this failure on the fixed-model side. -/
theorem no_native_switch : ¬ Nonempty (candidate false ⟶ candidate true) :=
  fun ⟨f⟩ => no_switch ⟨Fixed.homEquiv _ _ f⟩

end SHIGURE.Reconstruction.ChoiceExample
