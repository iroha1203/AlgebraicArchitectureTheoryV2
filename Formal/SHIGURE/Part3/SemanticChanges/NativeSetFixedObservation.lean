import Formal.SHIGURE.Part1.ObservedModels
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryChanges
import Formal.SHIGURE.Part3.SemanticChanges.NamedStructureMapRestriction

/-! # Designated observations in the actual fixed Set semantics

## Implementation notes

Construction 7.5's sixth equation refers to the designated target readout.
Use a typed name map out of the two-sort unary observation signature to
specify an observation of each theory. Setting 7.1 identifies its evaluation
in every pullback with the designated target readout at the translated state.
This identification precedes any choice of state map. One way to establish
it is a triangle of name maps in the actual quotient theory category.
The triangle expresses mutual derivability of the observations and permits
nonliteral term translations. The shared fixed structure and its fixed-model
maps supply the fixed value sort and its identity component.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory

/-- The state and value positions of a designated unary observation. -/
inductive ObservationSort : Type u
  | state
  | value

/-- Definition 2.2's signature for reading a single designated unary observation. -/
def observationSignature : Signature.{u} where
  SortType := ObservationSort
  Total := PUnit
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity _ := ⟨[ObservationSort.state], ObservationSort.value⟩
  relInputs p := nomatch p
  partialArity p := nomatch p
  quantityArity p := nomatch p

/-- Name one actual unary observation whose result lives in the shared fixed vocabulary. -/
structure DesignatedObservation {K : Signature.{u}} (P : ClosedFixedTheory K)
    (r : K.SortType) where
  /-- The two typed sorts and the original observation symbol. -/
  names : SignatureNames observationSignature P.theory.signature
  /-- The value sort has the prescribed fixed meaning. -/
  valueSort : names.onSort ObservationSort.value = P.names.val.onSort r

namespace DesignatedObservation

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K} {r : K.SortType}

/-- Compatibility of the designated symbols in the actual theory quotient. -/
def Compatible (o : DesignatedObservation P r) (p : DesignatedObservation Q r)
    (f : P ⟶ Q) : Prop :=
  o.names.ambientHom ≫ ClosedFixedTheory.Hom.theoryHom f = p.names.ambientHom

/-- The designated state is transported by the actual quotient sort map. -/
theorem state_eq {o : DesignatedObservation P r} {p : DesignatedObservation Q r}
    {f : P ⟶ Q} (compatible : o.Compatible p f) :
    Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) (o.names.onSort ObservationSort.state) =
      p.names.onSort ObservationSort.state := by
  change o.names.ambientHom ≫ ClosedFixedTheory.Hom.theoryHom f = p.names.ambientHom at compatible
  have hs := congrArg Theory.sortMap compatible
  rw [Theory.sortMap_comp, SignatureNames.ambientHom_sortMap,
    SignatureNames.ambientHom_sortMap] at hs
  exact congrFun hs ObservationSort.state

/-- The actual designated operation, evaluated in the prescribed observation carrier. -/
def read (o : DesignatedObservation P r) {D : Structure K} (A : P.fixedModels D)
    (x : A.model.obj.carrier (o.names.onSort ObservationSort.state)) : D.carrier r :=
  cast ((congrArg A.model.obj.carrier o.valueSort).trans (A.carrier_eq r))
    ((o.names.restrict A.model.obj).total PUnit.unit (Assignment.cons x Assignment.empty))

/-- Setting 7.1's actual pullback carrier identification at the observation's state sort. -/
def targetState (o : DesignatedObservation P r) (p : DesignatedObservation Q r)
    {f : P ⟶ Q} {D : Structure K} (B : Q.fixedModels D)
    (state : Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) (o.names.onSort ObservationSort.state) =
      p.names.onSort ObservationSort.state)
    (y : ((ClosedFixedTheory.pullback D f).obj B).model.obj.carrier
      (o.names.onSort ObservationSort.state)) :
    B.model.obj.carrier (p.names.onSort ObservationSort.state) :=
  cast (congrArg B.model.obj.carrier state)
    (cast (ClosedFixedTheory.pullbackObj_carrier D f B (o.names.onSort ObservationSort.state)) y)

/-- Setting 7.1's observation evaluation, quantified over each target and pullback state. -/
def EvaluationCompatible (o : DesignatedObservation P r) (p : DesignatedObservation Q r)
    (f : P ⟶ Q) (D : Structure K)
    (state : Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) (o.names.onSort ObservationSort.state) =
      p.names.onSort ObservationSort.state) : Prop :=
  ∀ (B : Q.fixedModels D) (y : ((ClosedFixedTheory.pullback D f).obj B).model.obj.carrier
      (o.names.onSort ObservationSort.state)),
    p.read B (o.targetState p B state y) = o.read ((ClosedFixedTheory.pullback D f).obj B) y

/-- Read the existing Part I encoding as a designated observation. -/
def ofObservedShape {T : Theory.{u}} (shape : ObservationShape T.signature) (i : shape.Index) :
    DesignatedObservation (⟨shape.theory T, shape.values⟩ : ClosedFixedTheory shape.valueSignature) i where
  names := {
    onSort := fun s => match s with
      | .state => .inl (shape.source i)
      | .value => .inr i
    onTotal := fun _ => .inr i
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    onQuantity := PEmpty.elim
    totalArity := fun _ => rfl
    relInputs r := PEmpty.elim r
    partialArity p := PEmpty.elim p
    quantityArity q := PEmpty.elim q }
  valueSort := rfl

/-- Its designated readout is the original independently given observation. -/
theorem read_ofObservedShape {T : Theory.{u}} {shape : ObservationShape T.signature}
    (A : ObservedModel T shape) (i : shape.Index) (x : A.model.obj.carrier (shape.source i)) :
    (ofObservedShape shape i).read A.encode x = A.observe i x := rfl

/-- The observation reduct after pullback is the actual designated target reduct. -/
theorem restrict_pullback_eq {o : DesignatedObservation P r}
    {p : DesignatedObservation Q r} {f : P ⟶ Q} (compatible : o.Compatible p f)
    {D : Structure K} (B : Q.fixedModels D) :
    o.names.restrict ((ClosedFixedTheory.pullback D f).obj B).model.obj =
      p.names.restrict B.model.obj := by
  change o.names.ambientHom ≫ ClosedFixedTheory.Hom.theoryHom f = p.names.ambientHom at compatible
  calc
    _ = ((Theory.modelPullback o.names.ambientHom).obj
        ((ClosedFixedTheory.pullback D f).obj B).model).obj :=
      (o.names.ambientHom_pullback_obj_restrict _).symm
    _ = ((Theory.modelPullback
        (o.names.ambientHom ≫ ClosedFixedTheory.Hom.theoryHom f)).obj B.model).obj := by
      rw [Theory.modelPullback_comp]
      rfl
    _ = _ := by
      rw [compatible, SignatureNames.ambientHom_pullback_obj_restrict]

/-- Transport along a sort equality commutes with the original structure map. -/
private theorem onSort_cast {T : Signature.{u}} {A B : Structure T}
    (g : StructureMap A B) {s t : T.SortType} (same : s = t) (x : A.carrier s) :
    cast (congrArg B.carrier same) (g.onSort s x) =
      g.onSort t (cast (congrArg A.carrier same) x) := by
  cases same
  rfl

/-- On the designated output, the actual map acts as the fixed identity. -/
private theorem fixed_value (o : DesignatedObservation P r) {D : Structure K}
    {A B : P.fixedModels D} (g : FixedModel.Hom A B)
    (x : A.model.obj.carrier (o.names.onSort ObservationSort.value)) :
    cast ((congrArg B.model.obj.carrier o.valueSort).trans (B.carrier_eq r))
        (g.modelHom.hom.onSort (o.names.onSort ObservationSort.value) x) =
      cast ((congrArg A.model.obj.carrier o.valueSort).trans (A.carrier_eq r)) x := by
  calc
    _ = cast (B.carrier_eq r) (cast (congrArg B.model.obj.carrier o.valueSort)
        (g.modelHom.hom.onSort (o.names.onSort ObservationSort.value) x)) := by
      rw [cast_cast]
    _ = cast (B.carrier_eq r) (g.modelHom.hom.onSort (P.names.val.onSort r)
        (cast (congrArg A.model.obj.carrier o.valueSort) x)) :=
      congrArg (cast (B.carrier_eq r)) (onSort_cast g.modelHom.hom o.valueSort x)
    _ = _ := by
      rw [g.fixes r]
      simp only [cast_cast]

/-- Every actual fixed-model arrow preserves the designated unary readout. -/
theorem read_map (o : DesignatedObservation P r) {D : Structure K}
    {A B : P.fixedModels D} (g : FixedModel.Hom A B)
    (x : A.model.obj.carrier (o.names.onSort ObservationSort.state)) :
    o.read B (g.modelHom.hom.onSort (o.names.onSort ObservationSort.state) x) =
      o.read A x := by
  have commutes := (o.names.restrictStructureMap g.modelHom.hom).total_comm PUnit.unit
    (Assignment.cons x Assignment.empty)
  simp only [Assignment.map_cons, Assignment.map_empty, SignatureNames.restrictStructureMap_apply]
    at commutes
  unfold read
  rw [← commutes]
  exact o.fixed_value g _

/-- Equal named reducts have the same observation on the same transported state. -/
private theorem read_cast {M N : Structure observationSignature.{u}} (same : M = N)
    {V : Type u} (valueM : M.carrier ObservationSort.value = V)
    (valueN : N.carrier ObservationSort.value = V)
    (state : M.carrier ObservationSort.state = N.carrier ObservationSort.state)
    (x : M.carrier ObservationSort.state) :
    cast valueN (N.total PUnit.unit (Assignment.cons (cast state x) Assignment.empty)) =
      cast valueM (M.total PUnit.unit (Assignment.cons x Assignment.empty)) := by
  subst N
  rfl

/-- A quotient triangle generates Setting 7.1's pointwise observation evaluation. -/
theorem evaluation_of_compatible {o : DesignatedObservation P r} {p : DesignatedObservation Q r}
    {f : P ⟶ Q} (compatible : o.Compatible p f) (D : Structure K) :
    o.EvaluationCompatible p f D (state_eq compatible) := by
  intro B y
  unfold targetState read
  rw [cast_cast]
  exact read_cast (restrict_pullback_eq compatible B) _ _ _ _

/-- Construction 7.5's sixth equation for every actual arrow under the observation evaluation. -/
theorem read_fixedHom_of_evaluation {o : DesignatedObservation P r} {p : DesignatedObservation Q r}
    {f : P ⟶ Q} {D : Structure K}
    {state : Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) (o.names.onSort ObservationSort.state) =
      p.names.onSort ObservationSort.state}
    (evaluates : o.EvaluationCompatible p f D state)
    {A : P.fixedModels D} {B : Q.fixedModels D}
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B))
    (x : A.model.obj.carrier (o.names.onSort ObservationSort.state)) :
    p.read B
        (cast (congrArg B.model.obj.carrier state)
          (LiteralMixed.fixedHomMaps f D A B g (o.names.onSort ObservationSort.state) x)) =
      o.read A x :=
  (evaluates B (g.modelHom.hom.onSort (o.names.onSort ObservationSort.state) x)).trans
    (o.read_map g x)

/-- The quotient triangle suffices to give the same equation for every actual arrow. -/
theorem read_fixedHom {o : DesignatedObservation P r} {p : DesignatedObservation Q r}
    {f : P ⟶ Q} (compatible : o.Compatible p f) {D : Structure K}
    {A : P.fixedModels D} {B : Q.fixedModels D}
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B))
    (x : A.model.obj.carrier (o.names.onSort ObservationSort.state)) :
    p.read B
        (cast (congrArg B.model.obj.carrier (state_eq compatible))
          (LiteralMixed.fixedHomMaps f D A B g (o.names.onSort ObservationSort.state) x)) =
      o.read A x :=
  read_fixedHom_of_evaluation (evaluation_of_compatible compatible D) g x

/-- The sixth equation reads the original completed variable family of the comparison data. -/
theorem read_raw_of_evaluation {o : DesignatedObservation P r} {p : DesignatedObservation Q r}
    {f : P ⟶ Q} {D : Structure K}
    {state : Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) (o.names.onSort ObservationSort.state) =
      p.names.onSort ObservationSort.state}
    (evaluates : o.EvaluationCompatible p f D state)
    {A : P.fixedModels D} {B : Q.fixedModels D}
    (H : LiteralMixed.LawfulVariableMaps f D A B)
    (x : A.model.obj.carrier (o.names.onSort ObservationSort.state)) :
    p.read B
        (cast (congrArg B.model.obj.carrier state)
          (LiteralMixed.completeMaps f D A B H.val (o.names.onSort ObservationSort.state) x)) =
      o.read A x := by
  have equation := read_fixedHom_of_evaluation evaluates (LiteralMixed.fixedHomEquiv f D A B H) x
  rwa [LiteralMixed.fixedHomMaps_apply, LiteralMixed.fixedHomEquiv_apply] at equation

end DesignatedObservation

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {I : J ⥤ ClosedFixedTheory K} {D : Structure K}

/-- Construction 7.5's literal observation equation for every raw change at any allowed index. -/
theorem arrow_observe (X : RawChange I D) {r : K.SortType}
    {o : DesignatedObservation (I.obj X.1) r}
    {p : DesignatedObservation (I.obj X.2.1) r}
    {state : Theory.sortMap (ClosedFixedTheory.Hom.theoryHom (I.map X.2.2.1))
        (o.names.onSort ObservationSort.state) = p.names.onSort ObservationSort.state}
    (evaluates : o.EvaluationCompatible p (I.map X.2.2.1) D state)
    (x : (arrow I D X).left.fiber.model.obj.carrier (o.names.onSort ObservationSort.state)) :
    p.read (arrow I D X).right.fiber
        (cast (congrArg (arrow I D X).right.fiber.model.obj.carrier state)
          (LiteralMixed.completeMaps (I.map X.2.2.1) D
            (arrow I D X).left.fiber (arrow I D X).right.fiber
            X.2.2.2.2.2.val (o.names.onSort ObservationSort.state) x)) =
      o.read (arrow I D X).left.fiber x :=
  DesignatedObservation.read_raw_of_evaluation evaluates X.2.2.2.2.2 x

end SHIGURE.SemanticChanges.NativeSetFixedTheory
