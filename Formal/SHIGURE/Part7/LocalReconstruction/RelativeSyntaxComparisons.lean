import Formal.SHIGURE.Part7.LocalReconstruction.RelativeGeneratorGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeOutputComparisons

/-! # Moving comparison words on local candidates (Setting 22.4)

## Implementation notes

Evaluate a transported word in the local groupoid of raw answers. Compare
it with the original arrow through the raw functor and the target reading.
Generator soundness suffices for the forward square. Recovery in the other
direction uses only faithfulness of the target reading. In particular the
transport functor need not be faithful.
-/

noncomputable section

universe b h r u v e z

namespace SHIGURE.Reconstruction.Relative.GeneratorGraphs

open CategoryTheory ConstrainedChanges

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  {H : U → RuleData.{r,u} S} [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  {P : ∀ a, RulePresentation.{r,u,v,e} (H a)} {Q : ∀ a, AdmissibleData (H a)}
  {L : RuleFamilyTransport P} {W : RuleComparisonWords L} {T : RuleRecordTransport Q}
  (m : RuleWordMeanings W T) {a b : U} (τ : a ⟶ b)
  (d : RuleFields.{r,u,v,z} (H b))

attribute [local instance] RuleFields.outputGroupoid

/-- The endpoint identifies the transported meaning with the actual
evaluation of the candidate in the target table. -/
def corner (x : FreeRuleGroupoid (P a).graph) :
    d.reading.obj ((T.map τ).obj ((P a).graph.freeEvaluation.obj x)) ≅
      (d.labels.words (Q b) d.reading (fun _ => rfl) (P b).graph).obj ((L.freeMap τ).obj x) :=
  d.reading.mapIso (transportedCandidateComparison (T := L) T τ (m.objects τ) x).symm ≪≫
    d.labels.evaluated (Q b) d.reading (fun _ => rfl) ((L.freeMap τ).obj x).as.candidate

/-- The square holds for arbitrary comparison words with inverses, using
only the action on primitive generating comparisons. -/
theorem word {x y : FreeRuleGroupoid (P a).graph} (f : x ⟶ y) :
    d.reading.map ((T.map τ).map ((P a).graph.freeEvaluation.map f)) ≫
        (corner m τ d y).hom =
      (corner m τ d x).hom ≫ (d.labels.words (Q b) d.reading (fun _ => rfl)
        (P b).graph).map ((L.freeMap τ).map f) := by
  have hf := freeEvaluation_transport (L.generators τ) (T.map τ)
    (m.objects τ) (m.generators τ) f
  let k := fun p => (transportedCandidateComparison (T := L) T τ (m.objects τ) p).inv
  change (T.map τ).map ((P a).graph.freeEvaluation.map f) ≫ k y =
    k x ≫ (P b).graph.freeEvaluation.map ((L.freeMap τ).map f) at hf
  let a' := fun p => (d.labels.evaluated (Q b) d.reading (fun _ => rfl)
    ((L.freeMap τ).obj p).as.candidate).hom
  change _ ≫ d.reading.map (k y) ≫ a' y =
    (d.reading.map (k x) ≫ a' x) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, hf, Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (d.reading.map (k x) ≫ ·)
    (d.labels.comparison (Q b) d.reading (fun _ => rfl) (P b).graph ((L.freeMap τ).map f))

/-- Even if two source words have the same transported meaning, the target
comparison in the square is unique as an arrow before reading. -/
theorem word_iff {x y : FreeRuleGroupoid (P a).graph} (f : x ⟶ y)
    (g : (T.map τ).obj ((P a).graph.freeEvaluation.obj x) ⟶
      (T.map τ).obj ((P a).graph.freeEvaluation.obj y)) :
    d.reading.map g ≫ (corner m τ d y).hom =
      (corner m τ d x).hom ≫ (d.labels.words (Q b) d.reading (fun _ => rfl)
        (P b).graph).map ((L.freeMap τ).map f) ↔
      g = (T.map τ).map ((P a).graph.freeEvaluation.map f) := by
  rw [← word m τ d f, cancel_mono, d.reading.map_injective.eq_iff]

end SHIGURE.Reconstruction.Relative.GeneratorGraphs
