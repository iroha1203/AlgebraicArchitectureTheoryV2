import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMovingTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeProblemSolutions

/-! # Transport of the reconstructed solution family (Theorem 22.5)

## Implementation notes

The action on local rules is formed using just the typed graphs and the
primitive formats at the two inputs. Its output component computes every
record in a pushed solution, including records without a syntax tree.
If the record comes from a local expression, we can also compute the
push by transporting that actual tree with all its parameters. This last
calculation does not enter the equivalence of all solutions.
-/

noncomputable section

universe b h v u w m k r e z n l i j

namespace SHIGURE.Reconstruction.Relative.Problem

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  (H : U → RuleData.{r,u} S) [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  (p : (moving.{b,h,v,u,w,m,k,r,e} H).Data)
  (d : ∀ a, RuleFields.{r,u,v,z} (H a))
  (models : ∀ a : U, Row.{m,w,n,l} ((ambient H p).obj ⟨a⟩))

local notation "Q" => Equiv.toFun (Geometry.Rows.assemble (predicates H)) (Sigma.fst (semantic H p))
local notation "T" => action H (ambient H p) (semantic H p)
local notation "A" => evaluation H (ambient H p) (semantic H p)
local notation "D" => presentation H (ambient H p) (semantic H p) d models

attribute [local instance] RuleFamily.rawAnswers RuleFamily.viewAnswers

/-- Assemble the actual action on rule trees in local names, on every type. -/
def localAction {a b : U} (τ : a ⟶ b) :
    RuleMap ((d a).labels.view (Q a)).rules ((d b).labels.view (Q b)).rules :=
  TypeGraphs.localize (d a).labels (d b).labels (Q a) (Q b)
    ((SyntaxTransport.movement (symbols H p) T (primitive H p)).raw τ)

/-- The local action sends every positive admissibility answer to a positive answer. -/
theorem local_admission {a b : U} (τ : a ⟶ b) :
    (localAction H p d τ).PreservesAdmissible
      ((d a).labels.view (Q a)).predicates ((d b).labels.view (Q b)).predicates :=
  SyntaxTransport.preserves (symbols H p) T (primitive H p) τ _ _

/-- Transport reads the actual output of the typed graph and the actual value
graph of the marked problem at every solution. -/
theorem moving_push (x : (A).Total) {a : U} (τ : x.base ⟶ a) :
    let c := ((D).total A).obj x
    let y := ((D).total A).obj (push x τ)
    y.fiber.fst.fst.obj =
        (localAction H p d τ).onData S.outputType c.fiber.fst.fst.obj ∧
      ((values H (ambient H p) (semantic H p)).2.val.1 x.base a τ).graph ()
        c.fiber.snd.as.val y.fiber.snd.as.val := by
  have hc := transported H (ambient H p) (semantic H p) d models x τ
  refine ⟨?_, hc.2.2⟩
  let y := ((D).total A).obj (push x τ)
  let L := SyntaxTransport.movement (symbols H p) T (primitive H p)
  have h : (L.raw τ).onData S.outputType x.fiber.fst.fst.obj =
      (d a).assembly.obj y.fiber.fst.fst.obj :=
    (TypeGraphs.data_entry _ _ _ _ _ _).mp ((output_entry H p τ _ _).mpr hc.1.symm)
  change y.fiber.fst.fst.obj =
    (TypeGraphs.localize (d x.base).labels (d a).labels (Q x.base) (Q a) (L.raw τ)).onData
      S.outputType ((d x.base).labels.data _ x.fiber.fst.fst.obj)
  rw [TypeGraphs.localize_data, h]
  exact (((d a).labels.data S.outputType).apply_symm_apply _).symm

/-- On a local candidate expression the same push can be computed recursively
in the target syntax. No choice of expression is needed on other records. -/
theorem moving_candidate (x : (A).Total) {a : U} (τ : x.base ⟶ a)
    (c : RuleCandidate ((d x.base).labels.view (Q x.base)).rules S.outputType)
    (hc : (((D).total A).obj x).fiber.fst.fst.obj = c.eval) :
    (((D).total A).obj (push x τ)).fiber.fst.fst.obj = ((localAction H p d τ).candidate c).eval := by
  rw [(moving_push H p d models x τ).1, hc, RuleMap.eval_candidate]

/-- Equation (22.4) over the primitive base reading, with the graph of the
typed rule transport checked on the record of every pushed solution. -/
theorem moving_solutions (N : Row.{b,h,i,j} U) :
    let F := (D).reading A N.reading
    F.IsEquivalence ∧
      F ⋙ Grothendieck.forget ((D).family A N.reading) =
        (A).projection ⋙ N.reading.functor ∧
      ∃ η : (D).total A ≅ F ⋙ includeAlong ((D).evaluation A).family N.reading.inverse,
        (∀ x, (η.hom.app x).base = N.reading.unitIso.hom.app x.base) ∧
        ∀ (x : (A).Total) (a : U) (τ : x.base ⟶ a),
          let c := ((D).total A).obj x
          let y := ((D).total A).obj (push x τ)
          y.fiber.fst.fst.obj = (localAction H p d τ).onData S.outputType c.fiber.fst.fst.obj := by
  refine ⟨((D).equivalence A N.reading).isEquivalence_functor, (D).projection A N.reading,
    (D).inputNames A N.reading, (D).inputNames_base A N.reading, ?_⟩
  exact fun x _ τ => (moving_push H p d models x τ).1

end SHIGURE.Reconstruction.Relative.Problem
