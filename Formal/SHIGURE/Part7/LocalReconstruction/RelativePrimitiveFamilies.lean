import Formal.SHIGURE.Part7.LocalReconstruction.RelativeAdmissibleInputs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeOutputComparisons

/-! # Moving rules assembled from primitive output fields (Theorem 22.5)

## Implementation notes

Use the raw field declarations of Setting 22.4 separately at each input.
Their comparison entries determine all maps before the admissibility test,
the marked endpoint and the evaluation. This derives the two raw functor
properties needed by the general family construction. Supplying those
properties on the accepted answers would already presume reconstruction
of the allowed comparison information.

The input and model rows use the base readings of Theorem 22.2 or 22.2a.
The transport formula concerns the assembled answer itself, including its
chosen parameter and witness. The comparison formula retains the specified
arrow of the input category even when that arrow is noninvertible.
-/

noncomputable section

universe b h v u w m k r z n l i j

namespace SHIGURE.Reconstruction.Relative.RuleFamily

open CategoryTheory ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U]
  {S : RuleShape.{r}} {H : U → RuleData.{r,u} S}
  [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  {Q : ∀ a, AdmissibleData (H a)} (T : RuleRecordTransport Q)
  {M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}}
  (B : FamilyComparison (semanticRuleFamily T) M)
  (point : FamilyComparison (terminalGroupoidFamily (B := U)) M)
  (d : ∀ a, RuleFields.{r,u,v,z} (H a))
  (models : ∀ a : U, Row.{m,w,n,l} (M.obj ⟨a⟩))

/-- Comparison tables of the raw outputs provide the local groupoid at each input. -/
local instance rawAnswers (a : U) : Groupoid.{z} ((d a).labels.Data S.outputType) :=
  (d a).answerGroupoid

/-- The table syntax at the output uses those same comparisons. -/
local instance viewAnswers (a : U) :
    Groupoid.{z} (((d a).labels.view (Q a)).rules.Data S.outputType) :=
  (d a).answerGroupoid

/-- The independently queried records and comparisons yield the presentation
for Construction 20.5. The raw reading is constructed prior to all predicates. -/
def fromFields : Presentation (fromCoefficientRule T B point) :=
  presentation T B point (fun a => (d a).labels) (fun a => (d a).reading)
    (fun _ _ => rfl) models

variable (A : Evaluation.{b,h,v,u,w,m,k} (fromCoefficientRule T B point))
  (N : Row.{b,h,i,j} U)

/-- Equation (22.4) for all solutions to a family given by raw fields.
Both the base category and the coefficient categories may change universes. -/
def fieldSolutions :
    A.Total ≌ (fromFields T B point d models).Local A N.reading :=
  solutions T B point (fun a => (d a).labels) (fun a => (d a).reading)
    (fun _ _ => rfl) models A N

/-- Assembly of a transported record gives the actual record of the moving
rule and its transported value. No injectivity of the value map is used. -/
theorem transported_fields (x : A.Total) {a : U} (τ : x.base ⟶ a) :
    let y := ((fromFields T B point d models).total A).obj (push x τ)
    (d a).assembly.obj y.fiber.fst.fst.obj = (T.map τ).obj x.fiber.fst.fst.obj ∧
      (d a).assembly.obj y.fiber.fst.fst.obj ∈ Q a S.outputType ∧
      y.fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val := by
  have h := transported T B point (fun a => (d a).labels) (fun a => (d a).reading)
    (fun _ _ => rfl) models A x τ
  have e := (congrArg (d a).assembly.obj h.1).trans
    (((d a).labels.data _).symm_apply_apply _)
  exact ⟨e, e.symm ▸ T.preserves τ _ x.fiber.fst.fst.property, h.2.2⟩

/-- The comparison of solutions at one input is the raw reading evaluated
on the underlying comparison of outputs, including all witness data. -/
theorem comparison_fields {a : U} {x y : A.family.obj ⟨a⟩} (f : x ⟶ y) :
    (((fromFields T B point d models).homEquiv A a x y f).fst.fst.hom =
      (d a).reading.map f.fst.fst.hom) :=
  comparison T B point (fun a => (d a).labels) (fun a => (d a).reading)
    (fun _ _ => rfl) models A f

/-- Every local comparison over the specified input arrow comes from a
unique global comparison over that same arrow, before passage to classes. -/
theorem comparison_over {x y : A.Total} (τ : x.base ⟶ y.base)
    (g : (fieldSolutions T B point d models A N).functor.obj x ⟶
      (fieldSolutions T B point d models A N).functor.obj y)
    (h : g.base = N.reading.functor.map τ) :
    ∃! f : x ⟶ y, f.base = τ ∧ (fieldSolutions T B point d models A N).functor.map f = g := by
  obtain ⟨f, ⟨h₁, h₂⟩, unique⟩ :=
    (fromFields T B point d models).unique_lift A N.reading (x := x) (y := y) g
  refine ⟨f, ⟨N.reading.functor.map_injective (h₁.trans h), h₂⟩, ?_⟩
  exact fun k hk => unique k ⟨(congrArg N.reading.functor.map hk.1).trans h.symm, hk.2⟩

end SHIGURE.Reconstruction.Relative.RuleFamily
