import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Rules

/-! # The two-point input with a nontrivial symmetry

## Implementation notes

A single input with all automorphisms of its two-point state set tests the
distinction in Construction 20.5 between comparison invariance and (20.2a).
The same mark-dependent evaluation works with the genuine action on the values
and fails with a trivial action. A moving rule lets the symmetry also change
the retained parameter itself.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.TwoPoint

open CategoryTheory SHIGURE.ConstrainedChanges

/-- The original two-element realization of this example of Construction 20.5. -/
def model : Core (Type 0) := ⟨Bool⟩

/-- The input groupoid keeps all isomorphisms of the same realization. -/
abbrev Inputs := InducedCategory (Core (Type 0)) (fun _ : Unit => model)

/-- The unique input with its full automorphism group. -/
def point : Inputs := (Unit.unit : Unit)

/-- The actual input functor of Construction 20.5. -/
def input : Inputs ⥤ Core (Type 0) := inducedFunctor _

/-- The automorphism exchanging the two points. -/
def swap : point ⟶ point :=
  ⟨⟨⟨Bool.not, Bool.not, by funext x; cases x <;> rfl, by funext x; cases x <;> rfl⟩⟩⟩

/-- The genuine action on the set of evaluation values. -/
def values : Inputs ⥤ Type 0 := input ⋙ Core.inclusion _

/-- A fixed record whose endpoint is the two-point realization. -/
def endpoint : Discrete Unit ⥤ Core (Type 0) := (Functor.const _).obj model

/-- The evaluation reads the image of the distinguished point through
the chosen identification. -/
def read (i : Inputs) (c : Discrete Unit) (α : endpoint.obj c ≅ input.obj i) : Bool :=
  α.hom.iso.hom false

/-- Fixed-input comparison invariance holds independently of the action
later imposed on values. -/
theorem read_invariant (i : Inputs) {c d : Discrete Unit} (γ : c ⟶ d)
    (α : endpoint.obj c ≅ input.obj i) (α' : endpoint.obj d ≅ input.obj i)
    (w : endpoint.map γ ≫ α'.hom = α.hom) : read i c α = read i d α' := by
  have h : α'.hom = α.hom := (Category.id_comp _).symm.trans w
  exact congrArg (fun k : model ⟶ input.obj i => k.iso.hom false) h.symm

/-- The genuine value action satisfies (20.2a) for every input comparison. -/
theorem read_transport {i j : Inputs} (τ : i ⟶ j) (c : Discrete Unit)
    (α : endpoint.obj c ≅ input.obj i) :
    read j c (α ≪≫ input.mapIso (asIso τ)) = values.map τ (read i c α) := rfl

/-- With the trivial value action, fixed-input invariance still holds but
the same evaluation violates (20.2a) on the exchange of points. -/
theorem not_read_transport_trivial :
    ¬ ∀ {i j : Inputs} (τ : i ⟶ j) (c : Discrete Unit) (α : endpoint.obj c ≅ input.obj i),
      read j c (α ≪≫ input.mapIso (asIso τ)) =
        ((Functor.const Inputs).obj Bool).map τ (read i c α) := by
  intro h
  exact (by decide : true ≠ false) (h swap ⟨()⟩ (Iso.refl _))

/-- In the converse independence test the records themselves have all
the symmetries of the two-point realization as comparisons. -/
def markValue (i c : Inputs) (α : input.obj c ≅ input.obj i) : Bool :=
  α.hom.iso.hom false

/-- Equation (20.2a) still holds on all marked records. -/
theorem mark_transport {i j : Inputs} (τ : i ⟶ j) (c : Inputs) (α : input.obj c ≅ input.obj i) :
    markValue j c (α ≪≫ input.mapIso (asIso τ)) = values.map τ (markValue i c α) := rfl

/-- Independently of (20.2a), changing the record by the exchange of
points can change the value at the very same input. -/
theorem not_mark_invariant :
    ¬ ∀ (i : Inputs) {c d : Inputs} (γ : c ⟶ d)
      (α : input.obj c ≅ input.obj i) (α' : input.obj d ≅ input.obj i),
      input.map γ ≫ α'.hom = α.hom → markValue i c α = markValue i d α' := by
  intro h
  exact (by decide : true ≠ false)
    (h point swap (input.mapIso (asIso swap)) (Iso.refl _) (Category.comp_id _))

/-- The admissible solution family for an arbitrary allowed-value subfunctor. -/
def evaluated (V : Subfunctor values) : Evaluation (fixed endpoint input) :=
  fixedEvaluation endpoint input values V read read_invariant read_transport

/-- The identity mark gives a solution when all values are allowed. -/
def initial : (evaluated ⊤).Total :=
  ⟨point, (evaluated ⊤).atInputObj point ⟨()⟩ (Iso.refl _) ⟨false, trivial⟩ rfl⟩

/-- Empty allowed values yield an empty fiber for the very same realization. -/
theorem no_solution : ¬ Nonempty ((evaluated ⊥).projection.Fiber point) := by
  rintro ⟨x⟩
  exact x.val.fiber.snd.as.property

/-- The fixed rule leaves its record unchanged but the exchange changes
the mark and the allowed value of the solution. -/
theorem transported_solution :
    initial.fiber.snd.as.val = false ∧ (push initial swap).fiber.snd.as.val = true ∧
      (push initial swap).fiber.fst.fst = initial.fiber.fst.fst :=
  ⟨rfl, rfl, rfl⟩

/-- Moving admissible records are labelled by a point of the realization.
Their endpoint is independent of that point. -/
def movingEndpoint :
    FamilyComparison (discreteValueFamily values) (constant Inputs (Core (Type 0))) where
  app _ := (Functor.const _).obj model
  naturality _ := Iso.refl _
  unit _ _ := Category.id_comp _
  composition _ _ _ := by
    change 𝟙 model ≫ 𝟙 _ = 𝟙 model ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- The same symmetry now acts nontrivially on the record parameter. -/
def labelled : Records Inputs :=
  letI : ∀ i : Inputs, IsGroupoid ((discreteValueFamily values).obj ⟨i⟩) := fun i =>
    inferInstanceAs (IsGroupoid (Discrete (values.obj i)))
  moving (discreteValueFamily values) movingEndpoint input

/-- The label is itself the evaluation, with invariance under the discrete
record comparisons and transport by the genuine action. -/
def labelEvaluation : Evaluation labelled where
  values := values
  allowed := ⊤
  read _ c _ := c.as
  invariant _ {_ _} γ _ _ _ := Discrete.eq_of_hom γ
  natural _ _ _ := rfl

/-- An actual solution of the moving rule. -/
def labelledInitial : labelEvaluation.Total :=
  ⟨point, labelEvaluation.atInputObj point ⟨false⟩ (Iso.refl _) ⟨false, trivial⟩ rfl⟩

/-- The moving case sends a record labelled by one point to a different
record and sends the value to that same second point. -/
theorem transported_label :
    labelledInitial.fiber.fst.fst.as = false ∧
    (push labelledInitial swap).fiber.fst.fst.as = true ∧
    (push labelledInitial swap).fiber.snd.as.val = true :=
  ⟨rfl, rfl, rfl⟩

section FixedPart

/-- A nullary rule with a named Boolean parameter, in the language of
Definition 8.1. Both records are independently admissible. -/
def shape : RuleShape where
  TypeName := Unit
  outputType := ()
  Rule := Unit
  arity _ := 0
  inputType _ _ := ()
  resultType _ := ()

/-- The rule records its parameter without imposing the fixed diagram yet. -/
def bitRule : RuleData shape where
  Data _ := Discrete Bool
  Parameter _ := Bool
  domain _ := Set.univ
  interpret _ x := ⟨x.val.1⟩

/-- The output of the rule is compared in the discrete groupoid of labels. -/
local instance bitGroupoid : Groupoid (bitRule.Data shape.outputType) :=
  inferInstanceAs (Groupoid (Discrete Bool))

/-- The full independent admissibility condition accepts both labels. -/
def admissible : AdmissibleData bitRule := fun _ => Set.univ

/-- The fixed declaration records the label as a one-object diagram. -/
def restriction : AdmissibleGroupoid bitRule admissible ⥤ Discrete Unit ⥤ Discrete Bool :=
  (show ObjectProperty (bitRule.Data shape.outputType) from admissible shape.outputType).ι ⋙
    Functor.const (Discrete Unit)

/-- Fixing the label to false is a condition on the retained identification. -/
def diagram : Discrete Unit ⥤ Discrete Bool := (Functor.const _).obj ⟨false⟩

/-- The chosen endpoint is the original two-point input. -/
def bitEndpoint : AdmissibleGroupoid bitRule admissible ⥤ Core (Type 0) :=
  (Functor.const _).obj model

/-- The allowed-value condition leaves the fixed part as the only
restriction on labels in this instance of Construction 20.5. -/
def fixedDiagramEvaluation : Evaluation (fixedRule restriction diagram bitEndpoint input) where
  values := values
  allowed := ⊤
  read _ _ α := α.hom.iso.hom false
  invariant i {_ _} _ α α' w := by
    have h : α'.hom = α.hom := (Category.id_comp _).symm.trans w
    exact congrArg (fun k : model ⟶ input.obj i => k.iso.hom false) h.symm
  natural _ _ _ := rfl

/-- The false record has an explicit fixed identification and yields
an actual object of the strict fiber. -/
def fixedDiagramSolution : fixedDiagramEvaluation.projection.Fiber point :=
  (fixedDiagramEvaluation.strictEquivalence point).functor.obj
    (fixedDiagramEvaluation.atInputObj point
      (endpointFiberObj restriction diagram ⟨⟨false⟩, trivial⟩ (Iso.refl _))
      (Iso.refl _) ⟨false, trivial⟩ rfl)

/-- The true record is independently admissible but cannot occur in a
solution. The exclusion follows from the mark on the fixed diagram. -/
theorem no_true_label (x : fixedDiagramEvaluation.Total) :
    x.fiber.fst.fst.fst.obj.as ≠ true := by
  have h : x.fiber.fst.fst.fst.obj.as = false :=
    Discrete.eq_of_hom (x.fiber.fst.fst.iso.hom.app ⟨()⟩)
  rw [h]
  decide

end FixedPart

end SHIGURE.SolutionFamily.TwoPoint
