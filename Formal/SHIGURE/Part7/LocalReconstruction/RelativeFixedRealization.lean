import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedEntries

/-! # The final comparison for moving typed rules with fixed parts (§22.3)

## Implementation notes

The comparison over the new input names contains a push along the input
unit. Check its entries and the action on every local solution, keeping
the additional fixed identification through both operations.
-/

noncomputable section

universe b h v u w m k s t r e z l n i j c f

namespace SHIGURE.Reconstruction.Relative.FixedProblem

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily Geometry

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  (H : U → RuleData.{r,u} S) [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  (p : (moving.{b,h,v,u,w,m,k,s,t,r,e} H).Data)
  (d : ∀ a, RuleFields.{r,u,v,z} (H a))
  (M : ∀ a : U, Row.{m,w,n,l} ((models H p).obj ⟨a⟩))
  (N : ∀ a : U, Row.{t,s,c,f} ((ambient (base H p) (extra H p)).obj ⟨a⟩))

local notation "P" => RuleFamily.fromFields (action H p) (endpoint H p) (point H p) d M
local notation "V" => restrict (base H p) (extra H p)
local notation "G" => diagram (base H p) (extra H p)
local notation "D" => Presentation.withFixed P V G N
local notation "A" => evaluation (base H p) (extra H p)
local notation "E" => values (base H p) (extra H p)

attribute [local instance] RuleFamily.rawAnswers RuleFamily.viewAnswers

/-- For every input arrow the two ways to transport agree on the whole
solution, with the evaluation performed on the enlarged records. -/
theorem reading_push (x : (A).Total) {a : U} (τ : x.base ⟶ a) :
    ((D).total A).obj (push x τ) = push (((D).total A).obj x) τ := by
  exact (P).fixed_read_push V G N A x τ
    ⟨_, RuleFamily.record_unit (action H p) (endpoint H p) (point H p) d M
      x.base x.fiber.fst.fst.fst⟩

variable (L : Row.{b,h,i,j} U)

/-- The output graph, both directions of the additional fixed identification
and the value in the final comparison at the new input name. -/
theorem final_entries (x : (A).Total) :
    let z := ((D).total A).obj x
    let w := z.fiber.fst.fst
    let y := ((D).reading A L.reading).obj x
    let τ := L.reading.unit.app x.base
    y.fiber.fst.fst.fst.obj = (onRules H p d τ).onData S.outputType w.fst.obj ∧
      y.fiber.fst.fst.iso = (P).fixedAction V G N τ w ∧
      ((E).2.val.1 x.base _ τ).graph () z.fiber.snd.as.val y.fiber.snd.as.val :=
  actual_push H p d M N (((D).total A).obj x) (L.reading.unit.app x.base)

/-- Every solution over the new base uses the original typed graph, the
actual fixed square and the original value graph at its assembled arrow. -/
theorem local_entries (z : (D).Local A L.reading) {a : L.tables} (σ : z.base ⟶ a) :
    let w := z.fiber.fst.fst
    let y := push z σ
    let τ := L.reading.inverse.map σ
    y.fiber.fst.fst.fst.obj = (onRules H p d τ).onData S.outputType w.fst.obj ∧
      y.fiber.fst.fst.iso = (P).fixedAction V G N τ w ∧
      ((E).2.val.1 _ _ τ).graph () z.fiber.snd.as.val y.fiber.snd.as.val :=
  actual_push H p d M N ⟨L.reading.inverse.obj z.base, z.fiber⟩ (L.reading.inverse.map σ)

/-- Equation (22.4) over the prescribed base reading for the primitive
tables with both fixed parts. The two equalities retain the entire solution
including the marked endpoint, the fixed identification and the value. -/
theorem solutions :
    let F := (D).reading A L.reading
    F.IsEquivalence ∧
      F ⋙ Grothendieck.forget ((D).family A L.reading) =
        (A).projection ⋙ L.reading.functor ∧
      (∀ (x : (A).Total) (a : U) (τ : x.base ⟶ a),
        ((D).total A).obj (push x τ) = push (((D).total A).obj x) τ) ∧
      ∀ x : (A).Total,
        (includeAlong ((D).evaluation A).family L.reading.inverse).obj (F.obj x) =
          ((D).total A).obj (push x (L.reading.unitIso.hom.app x.base)) := by
  have h := RuleFamily.fixed_solutions (action H p) (endpoint H p) (point H p)
    d M V G N A L
  exact h

end SHIGURE.Reconstruction.Relative.FixedProblem
