import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOnePointObservation
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Example
import Formal.SHIGURE.Part7.LocalReconstruction.RelativePrimitiveFamilies
import Mathlib.CategoryTheory.CodiscreteCategory

/-! # Distinct isomorphic output names in Setting 22.4

## Implementation notes

Use the nullary shape of Construction 20.5 with the codiscrete groupoid
on the two Boolean names. Every parameter is legal and the rule returns
that parameter. Both the endpoint and the evaluation are constant. Hence
the only way to distinguish the two solutions is to retain their records.

The terminal input isolates transport along its identity, which also
occurs in the final reading of (22.4) along the unit of the base equivalence.
The inverse chosen by essential surjectivity identifies the two outputs.
The inverse of the primitive labeling preserves each name and leaves
the comparison between the two available.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.NamedOutputExamples

open CategoryTheory ConstrainedChanges SolutionFamily Geometry
open PolynomialCandidateIndexedExecution (onePointObservation)
open SolutionFamily.TwoPoint (shape)

attribute [local instance] RuleFields.viewGroupoid

/-- The sole input of this instance of Construction 20.5. -/
abbrev point : Discrete Unit := ⟨()⟩

/-- The nullary application of Definition 8.1 returns its Boolean parameter. -/
def rules : RuleData.{0,0} shape where
  Data _ := Codiscrete Bool
  Parameter _ := Bool
  domain _ := Set.univ
  interpret _ x := ⟨x.val.1⟩

/-- The unique comparison between any two output names is invertible. -/
local instance outputGroupoid : Groupoid (rules.Data shape.outputType) :=
  Groupoid.ofHomUnique (C := Codiscrete Bool) (fun {_ _} => inferInstanceAs (Unique Unit))

/-- Both names pass the independent test of Definition 8.1. -/
def allowed (_ : Discrete Unit) : AdmissibleData rules := fun _ => Set.univ

/-- The primitive action fixes every record and every comparison. -/
def transport : RuleRecordTransport (R := fun _ : Discrete Unit => rules) allowed where
  map _ := 𝟭 _
  preserves _ _ h := h
  unit _ := Iso.refl _
  comp _ _ := Iso.refl _
  left_triangle _ _ := rfl
  right_triangle _ _ := rfl
  pentagon _ _ _ _ := rfl

/-- Setting 22.4 queries the data, parameters and comparisons separately. -/
def fields : RuleFields.{0,0,0,0} rules where
  data _ := Rows.point _
  parameter _ := Rows.point _
  comparison _ _ := Rows.point _

local notation "β₀" => onePointObservation (semanticRuleFamily transport)
local notation "a₀" => onePointObservation (terminalGroupoidFamily (B := Discrete Unit))

/-- The local records of Setting 22.4 come from the primitive rows before evaluation. -/
def presentation : Presentation (fromCoefficientRule transport β₀ a₀) :=
  RuleFamily.fromFields transport β₀ a₀ (fun _ => fields)
    (fun _ => Row.ofEquivalence (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1})))

/-- The input predicate accepts each raw Boolean output of Definition 8.1. -/
def admitted (p : Bool) : AdmissibleGroupoid rules (allowed point) :=
  ⟨⟨p⟩, trivial⟩

/-- The primitive reading of the admissible output with parameter `p`. -/
def record (p : Bool) : presentation.records point :=
  (presentation.record point).functor.obj (admitted p)

/-- The empty tuple belongs to the domain at either parameter of Definition 8.1. -/
private theorem nullary_evaluates (p : Bool) :
    RuleEvaluates (R := rules) (.app () p (fun i => Fin.elim0 i)) (Codiscrete.mk p) :=
  RuleEvaluates.app (R := rules) () p (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (Set.mem_univ _)

/-- A nullary tree in the local syntax, with a proof of definedness from its domain. -/
def candidate (p : Bool) :
    RuleCandidate (fields.labels.view (allowed point)).rules shape.outputType :=
  (fields.labels.candidates (allowed point) _) ⟨.app () p (fun i => Fin.elim0 i),
    ⟨Codiscrete.mk p, nullary_evaluates p⟩⟩

/-- The local syntax evaluates to the named raw answer used in the proof of (22.5). -/
theorem candidate_eval (p : Bool) : (candidate p).eval = (record p).obj := by
  unfold candidate
  rw [Labels.evaluate]
  apply congrArg (fields.labels.data shape.outputType)
  exact (RuleCandidate.eval_eq_iff _ _).mpr (nullary_evaluates p)

/-- The primitive answer itself distinguishes the two outputs of Definition 8.1. -/
theorem record_ne : record false ≠ record true :=
  fun h => Bool.false_ne_true (congrArg
    (fun x : presentation.records point => (fields.assembly.obj x.obj).as) h)

/-- The named parameters remain distinct in the actual table syntax of Setting 22.4. -/
theorem candidate_ne : candidate false ≠ candidate true := by
  intro h
  have e := congrArg RuleCandidate.eval h
  rw [candidate_eval, candidate_eval] at e
  exact record_ne (ObjectProperty.FullSubcategory.ext e)

/-- The local reading retains both directions of the raw comparison of records. -/
def comparison : record false ≅ record true :=
  (presentation.record point).functor.mapIso
    (show admitted false ≅ admitted true from ObjectProperty.isoMk _ ⟨(), (), rfl, rfl⟩)

/-- The actual local action in Construction 20.5 fixes each admissible name. -/
theorem transport_id (x : presentation.records point) :
    (presentation.localRecords.changes.map (𝟙 point).toLoc).toFunctor.obj x = x := by
  apply ObjectProperty.FullSubcategory.ext
  exact (fields.labels.data shape.outputType).apply_symm_apply x.obj

/-- The two transported outputs remain distinct and have mutually inverse comparisons. -/
theorem transported_names :
    let T := (presentation.localRecords.changes.map (𝟙 point).toLoc).toFunctor
    T.obj (record false) ≠ T.obj (record true) ∧
      Nonempty (T.obj (record false) ≅ T.obj (record true)) := by
  intro T
  exact ⟨fun h => record_ne ((transport_id _).symm.trans (h.trans (transport_id _))),
    ⟨T.mapIso comparison⟩⟩

/-- For the inverse selected by essential surjectivity, isomorphic targets
give equal predicates on possible preimages and hence the same choice. -/
private theorem chosen_preimage {X Y : Type} [Category.{0} X] [Category.{0} Y]
    (F : X ⥤ Y) [F.IsEquivalence] {x y : Y} (i : x ≅ y) :
    F.asEquivalence.inverse.obj x = F.asEquivalence.inverse.obj y := by
  have choose_eq {p q : X → Prop} (hp : ∃ z, p z) (hq : ∃ z, q z)
      (e : ∀ z, p z ↔ q z) : hp.choose = hq.choose := by
    have he := funext fun z => propext (e z)
    subst q
    rfl
  exact choose_eq (p := fun z => Nonempty (F.obj z ≅ x)) (q := fun z => Nonempty (F.obj z ≅ y))
    (Functor.EssSurj.mem_essImage (F := F) x) (Functor.EssSurj.mem_essImage (F := F) y)
    (fun _ => ⟨Nonempty.map (· ≪≫ i), Nonempty.map (· ≪≫ i.symm)⟩)

/-- On the very same reading, assembly of the specified fields separates
the outputs identified by the inverse from essential surjectivity. -/
theorem inverse_names :
    let e := presentation.record point
    e.inverse.obj (record false) ≠ e.inverse.obj (record true) ∧
      e.functor.asEquivalence.inverse.obj (record false) =
        e.functor.asEquivalence.inverse.obj (record true) := by
  intro e
  exact ⟨fun h => Bool.false_ne_true (congrArg
    (fun x : (fromCoefficientRule transport β₀ a₀).changes.obj ⟨point⟩ => x.obj.as) h),
    chosen_preimage e.functor comparison⟩

/-- A constant allowed value satisfies both comparison invariance and (20.2a). -/
def evaluation : Evaluation (fromCoefficientRule transport β₀ a₀) where
  values := (Functor.const _).obj Unit
  allowed := ⊤
  read _ _ _ := ()
  invariant _ {_ _} _ _ _ _ := rfl
  natural _ _ _ := rfl

/-- The marked solution of Construction 20.5 for each parameter. -/
def solution (p : Bool) : evaluation.Total :=
  ⟨point, evaluation.atInputObj point (admitted p) (Iso.refl _) ⟨(), trivial⟩ rfl⟩

/-- Keep the same rows and forward functors, replacing only the record
equivalence by the one obtained from its forward functor. -/
private def byRepresentatives : Presentation (fromCoefficientRule transport β₀ a₀) :=
  { presentation with record := fun i => (presentation.record i).functor.asEquivalence }

/-- Choosing representatives identifies the two outputs in the local
action and in the final functor of (22.4), even over the identity input. -/
theorem representatives_identify :
    let T := (byRepresentatives.localRecords.changes.map (𝟙 point).toLoc).toFunctor
    let F := byRepresentatives.reading evaluation CategoryTheory.Equivalence.refl
    T.obj (record false) = T.obj (record true) ∧
      (F.obj (solution false)).fiber.fst.fst = (F.obj (solution true)).fiber.fst.fst := by
  have h := congrArg (presentation.record point).functor.obj inverse_names.2
  exact ⟨h, h⟩

/-- Both the actual local push and the reindexed reading in (22.4) retain
the given name, although the two parameters have the same evaluation. -/
theorem solution_names (p : Bool) :
    let x := (presentation.total evaluation).obj (solution p)
    let y := (presentation.reading evaluation CategoryTheory.Equivalence.refl).obj (solution p)
    (push x (𝟙 point)).fiber.fst.fst = record p ∧
      y.fiber.fst.fst = record p ∧ y.fiber.snd.as.val = () :=
  ⟨transport_id (record p), transport_id (record p), rfl⟩

/-- The final comparison in (22.4) relates the two solutions by an actual
isomorphism over the terminal input while keeping their records distinct. -/
theorem solution_comparison :
    let F := presentation.reading evaluation CategoryTheory.Equivalence.refl
    (F.obj (solution false)).fiber.fst.fst ≠ (F.obj (solution true)).fiber.fst.fst ∧
      Nonempty (F.obj (solution false) ≅ F.obj (solution true)) := by
  intro F
  letI := evaluation.total_isGroupoid
  let f := evaluation.compare (solution false) (solution true) (𝟙 point)
    (ObjectProperty.homMk ()) (by apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim) rfl
  exact ⟨fun h => record_ne ((solution_names false).2.1.symm.trans
    (h.trans (solution_names true).2.1)), ⟨F.mapIso (asIso f)⟩⟩

end SHIGURE.Reconstruction.Relative.NamedOutputExamples
