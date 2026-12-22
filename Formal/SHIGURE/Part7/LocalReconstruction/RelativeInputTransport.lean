import Formal.SHIGURE.Part7.LocalReconstruction.RelativeLocalTransport

/-! # The actual transport over the reconstructed input category (§22.3)

## Implementation notes

Reindexing at the last step of (22.4) pushes the marked solution along
the unit of the given input equivalence. Even for the identity reading
this step uses the specified pseudofunctor on the identity arrow. Keep
that action explicit. On a later local input arrow the graph is the one
at its assembled arrow. Neither action needs to fix literal names.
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

variable (N : Row.{b,h,i,j} U)

/-- The output and value in the actual comparison of (22.4) are obtained
by the typed action and the value graph along the given input unit. -/
theorem final_entries (x : (A).Total) :
    let y := ((D).reading A N.reading).obj x
    let c := ((D).total A).obj x
    let τ := N.reading.unitIso.hom.app x.base
    y.fiber.fst.fst.obj = (localAction H p d τ).onData S.outputType c.fiber.fst.fst.obj ∧
      ((values H (ambient H p) (semantic H p)).2.val.1 x.base _ τ).graph ()
        c.fiber.snd.as.val y.fiber.snd.as.val :=
  actual_push H p d models (((D).total A).obj x) (N.reading.unitIso.hom.app x.base)

/-- Include both steps in the action on a local expression. First move
the supplied tree along the given arrow, then along the input unit. -/
theorem final_candidate (x : (A).Total) {a : U} (τ : x.base ⟶ a)
    (c : RuleCandidate ((d x.base).labels.view (Q x.base)).rules S.outputType)
    (hc : (((D).total A).obj x).fiber.fst.fst.obj = c.eval) :
    (((D).reading A N.reading).obj (push x τ)).fiber.fst.fst.obj =
      ((localAction H p d (N.reading.unitIso.hom.app a)).candidate
        ((localAction H p d τ).candidate c)).eval := by
  rw [(final_entries H p d models N (push x τ)).1, moving_candidate H p d models x τ c hc]
  exact (RuleMap.eval_candidate _ _).symm

/-- At any local input, on any local solution, the transport in the
reindexed total category uses the graphs at the assembled input arrow. -/
theorem local_entries (z : (D).Local A N.reading) {b : N.tables} (σ : z.base ⟶ b) :
    let y := push z σ
    let τ := N.reading.inverse.map σ
    y.fiber.fst.fst.obj = (localAction H p d τ).onData S.outputType z.fiber.fst.fst.obj ∧
      ((values H (ambient H p) (semantic H p)).2.val.1 _ _ τ).graph ()
        z.fiber.snd.as.val y.fiber.snd.as.val :=
  actual_push H p d models ⟨N.reading.inverse.obj z.base, z.fiber⟩ (N.reading.inverse.map σ)

end SHIGURE.Reconstruction.Relative.Problem
