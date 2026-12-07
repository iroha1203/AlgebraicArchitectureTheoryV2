import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordPaths
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeStateTransportExamples

/-! # Different original witnesses with the same semantic path evaluation

The original independently admissible record retains a Boolean decoration.
Both records induce the same real model arrow; their witnessed paths cannot
be compared. Their semantic nerve images and evaluations nevertheless agree.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeRecordPathExamples

open CategoryTheory SHIGURE.SemanticChanges VariableNativeRecords NativeTransportExamples

/-- Identity raw data on the actual unary Boolean model. -/
def entry : Entry theory theory :=
  ⟨Interpretation.identity theory, ⟨target.obj, target.obj, fun _ x => x⟩⟩

/-- Both written endpoint Laws and all primitive graphs are tested on the raw data. -/
theorem entry_preserves : entry.change.rawPrimitivePreserves where
  operation op xs y held := by
    apply (replacement_graph target op (xs.map (fun _ x => x)) y).2
    simpa only [Assignment.map_id] using held
  relation r := nomatch r
  partialDomain p := nomatch p

/-- A discrete Boolean decoration records two genuinely distinct witnesses. -/
def marks : Decorations theory theory :=
  ((Functor.const _).obj (Cat.of (Discrete Bool))).toPseudoFunctor'

/-- The original Boolean witness survives independent admission. -/
def marked (b : Bool) : Adm marks (fun _ => True) :=
  ⟨record marks entry ⟨b⟩,
    ⟨target.property, target.property, entry_preserves, trivial⟩⟩

/-- No comparison in the original record groupoid can replace false by true. -/
theorem witness_no_comparison : ¬ Nonempty (marked false ⟶ marked true) := by
  rintro ⟨g⟩
  have impossible := Discrete.eq_of_hom (witnessComparison marks g.hom)
  change false = true at impossible
  exact Bool.false_ne_true impossible

/-- Both witnesses enter the actual one-edge native path constructor. -/
def path (b : Bool) := NativeRecordPaths.single marks (fun _ => True) (marked b)

/-- Original paths retain the full distinct witness value. -/
theorem paths_distinct : path false ≠ path true := by
  intro same
  have impossible := congrArg (fun p => (p.edge 0).obj.of.fiber.as) same
  exact Bool.false_ne_true impossible

/-- Full path comparisons would give the forbidden original witness comparison. -/
theorem paths_no_comparison : ¬ Nonempty (path false ⟶ path true) := by
  rintro ⟨a⟩
  exact witness_no_comparison ⟨a.edge 0⟩

/-- The nerve too records semantic arrows rather than inventing witness comparisons. -/
theorem same_nerve : (NativeRecordPaths.toNerve marks (fun _ => True) 1).obj (path false) =
    (NativeRecordPaths.toNerve marks (fun _ => True) 1).obj (path true) := rfl

/-- Forgetting the original witnesses produces exactly the same actual semantic arrow. -/
theorem same_evaluation :
    (generalPathEvaluate (realChangeFunctor marks (fun _ => True)) 1).obj (path false) =
      (generalPathEvaluate (realChangeFunctor marks (fun _ => True)) 1).obj (path true) := by
  exact congrArg (fun d : ChangeNerveGroupoid TotalModel 1 =>
    Core.mk ((diagramLongArrow 1).obj d.of)) same_nerve

/-- The two original records are composable at the actual common total model. -/
def twoRecords : GeneralPathJoin (realChangeFunctor marks (fun _ => True)) 1 1 :=
  NativeRecordPaths.pair marks (fun _ => True) (marked false) (marked true) (Iso.refl _)

/-- The actual two-step evaluation inserts the common model's identity comparison. -/
theorem twoRecords_evaluate :
    ((generalJoinEvaluate (realChangeFunctor marks (fun _ => True)) 1 1).obj twoRecords).of.hom =
      totalState marks (fun _ => True) (marked false) ≫
        totalState marks (fun _ => True) (marked true) := by
  dsimp only [twoRecords, NativeRecordPaths.pair, generalConcat, generalJoinEvaluate,
    Core.functorToCore]
  rw [NativeRecordPaths.single_evaluate, NativeRecordPaths.single_evaluate]
  change totalState marks (fun _ => True) (marked false) ≫ 𝟙 _ ≫
    totalState marks (fun _ => True) (marked true) = _
  exact congrArg (fun f => totalState marks (fun _ => True) (marked false) ≫ f)
    (Category.id_comp (totalState marks (fun _ => True) (marked true)))

end SHIGURE.ConstrainedChanges.NativeRecordPathExamples
