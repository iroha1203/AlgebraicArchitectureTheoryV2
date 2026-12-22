import Formal.SHIGURE.Part7.LocalReconstruction.RelativeInputTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativePushEquality
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecordCoherence

/-! # Equation (22.4) with the actual transport on both sides

## Implementation notes

Both continuations of the primitive table share their action on output
records. Reading after a push and pushing the read solution agree on the
entire solution, including the two pullback identifications. Reindexing
along the input equivalence still requires the specified input unit.
We check its action and that of every subsequent local arrow separately.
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

/-- The two paths through the transport square agree as marked solutions.
No strict law on the pseudofunctor or discreteness of the record groupoids
is assumed. -/
theorem reading_push (x : (A).Total) {a : U} (τ : x.base ⟶ a) :
    ((D).total A).obj (push x τ) = push (((D).total A).obj x) τ :=
  (D).total_push_eq A x τ (RuleFamily.recordReading_naturality T
    ((ComparisonFields.tables _ (ambient H p)).assemble (endpoint H (ambient H p) (semantic H p)))
    ((ComparisonFields.tables _ (ambient H p)).assemble (realization H (ambient H p) (semantic H p)))
    d models τ x.fiber.fst.fst)

variable (N : Row.{b,h,i,j} U)

/-- Returning only the input name of an object in (22.4) gives the
actual reading of the original solution pushed along the input unit. -/
theorem final_reading (x : (A).Total) :
    (includeAlong ((D).evaluation A).family N.reading.inverse).obj
        (((D).reading A N.reading).obj x) =
      ((D).total A).obj (push x (N.reading.unitIso.hom.app x.base)) :=
  (reading_push H p d models x (N.reading.unitIso.hom.app x.base)).symm

/-- Equation (22.4) over the primitive base reading. Check the full
transport square, the final output and value at every original solution,
and the output and value of every push in the local category. -/
theorem moving_solutions :
    let F := (D).reading A N.reading
    F.IsEquivalence ∧
      F ⋙ Grothendieck.forget ((D).family A N.reading) =
        (A).projection ⋙ N.reading.functor ∧
      ∃ η : (D).total A ≅ F ⋙ includeAlong ((D).evaluation A).family N.reading.inverse,
        (∀ x, (η.hom.app x).base = N.reading.unitIso.hom.app x.base) ∧
        (∀ (x : (A).Total) (a : U) (τ : x.base ⟶ a),
          ((D).total A).obj (push x τ) = push (((D).total A).obj x) τ ∧
          (((D).total A).obj (push x τ)).fiber.fst.fst.obj =
            (localAction H p d τ).onData S.outputType (((D).total A).obj x).fiber.fst.fst.obj) ∧
        (∀ x : (A).Total,
          let y := F.obj x
          let c := ((D).total A).obj x
          let τ := N.reading.unitIso.hom.app x.base
          y.fiber.fst.fst.obj = (localAction H p d τ).onData S.outputType c.fiber.fst.fst.obj ∧
            ((values H (ambient H p) (semantic H p)).2.val.1 x.base _ τ).graph ()
              c.fiber.snd.as.val y.fiber.snd.as.val) ∧
        ∀ (z : (D).Local A N.reading) (b : N.tables) (σ : z.base ⟶ b),
          let y := push z σ
          let τ := N.reading.inverse.map σ
          y.fiber.fst.fst.obj = (localAction H p d τ).onData S.outputType z.fiber.fst.fst.obj ∧
            ((values H (ambient H p) (semantic H p)).2.val.1 _ _ τ).graph ()
              z.fiber.snd.as.val y.fiber.snd.as.val :=
  ⟨((D).equivalence A N.reading).isEquivalence_functor, (D).projection A N.reading,
    (D).inputNames A N.reading, (D).inputNames_base A N.reading,
    fun x _ τ => ⟨reading_push H p d models x τ, (moving_push H p d models x τ).1⟩,
    final_entries H p d models N, fun z _ σ => local_entries H p d models N z σ⟩

end SHIGURE.Reconstruction.Relative.Problem
