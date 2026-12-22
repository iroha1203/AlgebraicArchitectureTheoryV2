import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueActions
import Formal.SHIGURE.Part7.LocalReconstruction.NamedChoice

/-! # A choice on an observed two-element carrier (Theorem 23.2)

## Implementation notes

Use the expansion of Theorem 22.2 with a unary observation, a partial
identity, a true predicate and a nullary choice. Exchanging both elements
respects all four graphs in both directions when the chosen values are
exchanged. The same comparison fails at the prescribed observation sort.
We keep the value names separate from the arbitrary choice of witness.
-/

namespace SHIGURE.FiniteDetermination.Search.FixedValueExample

open CategoryTheory Observation Labeling Reconstruction Reconstruction.ChoiceExample

/-- Every symbol family is a singleton in this expansion. -/
def single : Enumeration Unit := ⟨[()], fun _ => .head _⟩

/-- The two possible values of both the observation and the chosen quantity. -/
def two : Enumeration Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

/-- All declarations, including the existential Law on the chosen expansion. -/
def input : Inventory augmented.theory where
  frame := ⟨fun _ => Bool, Set.univ, Unit, fun _ => Unit⟩
  data := {
    carrier := fun _ => two
    carrierEq := fun _ => inferInstanceAs (DecidableEq Bool)
    total := single
    totalEq := inferInstanceAs (DecidableEq Unit)
    relation := single
    relationEq := inferInstanceAs (DecidableEq Unit)
    partialOp := single
    partialOpEq := inferInstanceAs (DecidableEq Unit)
    quantity := single
    quantityEq := inferInstanceAs (DecidableEq Unit)
    slot := single
    slotEq := inferInstanceAs (DecidableEq Unit)
    value := fun _ => single }
  sorts := single
  sortEq := inferInstanceAs (DecidableEq Unit)
  laws := ⟨[.inr ()], fun
    | .inl e => nomatch e
    | .inr () => .head _⟩

/-- The unique type has exactly the identity interpretation. -/
def labels : Labeling.{0} (Discrete Unit) where
  theory _ := augmented.theory
  input _ := input
  word _ := Interpretation.identity _
  word_id _ := rfl
  word_comp _ _ := (Category.id_comp (𝟙 augmented.theory)).symm

/-- Both values have their prescribed names at the single fixed sort. -/
def fixed : ValueNames labels where
  Name := Bool
  equal := inferInstance
  name _ x := some x.2
  defined _ _ := iff_of_true rfl (Set.mem_univ _)
  unique _ x y _ hx hy := by
    rcases x with ⟨⟨⟩,x⟩
    rcases y with ⟨⟨⟩,y⟩
    exact congrArg (Sigma.mk ()) (Option.some.inj (hx.trans hy.symm))

/-- A primitive table carrying one of the two witnesses. -/
def world (b : Bool) : World input.frame where
  total _ x := x.head
  partialOp _ x := some x.head
  relation _ _ := true
  quantity _ _ := b
  slot _ := ()

/-- Reading a partial identity is independent of the presentation of its domain. -/
private theorem partial_identity {X : Type} (p q : Unit → X → Prop) (h : p = q)
    (f : X → Bool) :
    HEq (fun i (a : {x // p i x}) => f a.val) (fun i (a : {x // q i x}) => f a.val) := by
  subst q
  rfl

/-- The enumerated world is exactly the model of the existing named-choice example. -/
theorem world_model (b : Bool) : (world b).model = (candidate b).model.obj := by
  have h : (world b).model.partialDomain = (candidate b).model.obj.partialDomain := by
    funext p x
    exact propext (iff_of_true rfl (Or.inl rfl))
  refine Structure.ext rfl HEq.rfl ?_ (heq_of_eq h) ?_ HEq.rfl
  · apply heq_of_eq
    funext r
    exact Set.ext fun _ => iff_of_true rfl (Or.inl rfl)
  · exact partial_identity (X := Assignment input.frame.carrier [()])
      (world b).model.partialDomain (candidate b).model.obj.partialDomain
      h (fun x => x.head)

/-- The actual endpoint including the existential Law and the choice. -/
def point (b : Bool) : labels.Node :=
  ⟨⟨()⟩,world b,by rw [world_model]; exact (candidate b).model.property⟩

/-- A valid ambient comparison on both carriers, including their inverse tables. -/
def exchange : point false ⟶ point true :=
  ⟨𝟙 _, (fun _ => Bool.not, fun _ => Bool.not),
    ((labels.isoScan _ (point false).value (point true).value).correct _).mp rfl⟩

/-- The ambient isomorphism is rejected on the fixed value carrier. Both directions
of the identity are retained. The same distinction holds in the native category. -/
theorem fixed_choice :
    fixed.check (𝟙 (point false)) = true ∧ fixed.check exchange = false ∧
    ¬ fixed.Preserves exchange ∧ ¬ Nonempty (candidate false ⟶ candidate true) :=
  ⟨(fixed.check_iff _).mpr (fixed.preserves_id _), rfl,
    fun h => Bool.false_ne_true ((fixed.check_iff exchange).mpr h), no_native_switch⟩

end SHIGURE.FiniteDetermination.Search.FixedValueExample
