import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedData

/-! # Actual local entries in the presence of a fixed part (§22.3)

## Implementation notes

Project the first leg only for the typed expression and map on records.
Keep the other two components of the pullback for the required square.
Read the last graph on the value of that same marked solution.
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
local notation "D" => presentation H p d M N
local notation "A" => evaluation (base H p) (extra H p)
local notation "E" => values (base H p) (extra H p)

attribute [local instance] RuleFamily.rawAnswers RuleFamily.viewAnswers

/-- The underlying record of every moved table is given by the typed
rule transport, including names outside the generated expressions. -/
theorem actual_transport {a b : U} (τ : a ⟶ b) (x : (D).records a) :
    (((D).localRecords.changes.map τ.toLoc).toFunctor.obj x).fst.obj =
      (onRules H p d τ).onData S.outputType x.fst.obj := by
  let L := SyntaxTransport.movement (symbols H p) (action H p) (primitive H p)
  change (d b).labels.data _ (((action H p).map τ).obj ((d a).assembly.obj x.fst.obj)) =
    (d b).labels.data _ ((L.raw τ).onData S.outputType ((d a).assembly.obj x.fst.obj))
  exact congrArg ((d b).labels.data _)
    ((SyntaxTransport.meanings (symbols H p) (action H p) (primitive H p)).objects τ _)

/-- The moved local comparison has the original arrow graph on typed outputs. -/
theorem actual_comparison {a b : U} (τ : a ⟶ b) {x y : (D).records a} (g : x ⟶ y) :
    (((D).localRecords.changes.map τ.toLoc).toFunctor.map g).fst.hom =
      (d b).reading.map (((action H p).map τ).map ((d a).assembly.map g.fst.hom)) := by
  refine (congrArg (fun f => f.hom) ((P).fixed_map V G N τ g)).trans ?_
  change (d b).reading.map (((action H p).map τ).map
    (((d a).exactRecords (admission H p a)).inverse.map g.fst).hom) = _
  rw [RuleFields.exactRecords_inverse_map]

/-- Whenever the chosen underlying record comes from a typed tree, the
actual transport uses its transported parameters and interpretation. -/
theorem actual_candidate {a b : U} (τ : a ⟶ b) (x : (D).records a)
    (y : RuleCandidate ((d a).labels.view (admission H p a)).rules S.outputType)
    (h : x.fst.obj = y.eval) :
    (((D).localRecords.changes.map τ.toLoc).toFunctor.obj x).fst.obj =
      ((onRules H p d τ).candidate y).eval := by
  rw [actual_transport, h, RuleMap.eval_candidate]

/-- The output, the entire fixed identification and the supplied value
graph are checked at the same local solution and the same input arrow. -/
theorem actual_push (x : ((D).evaluation A).Total) {a : U} (τ : x.base ⟶ a) :
    let y := push x τ
    let w := x.fiber.fst.fst
    y.fiber.fst.fst.fst.obj = (onRules H p d τ).onData S.outputType w.fst.obj ∧
      y.fiber.fst.fst.iso = (P).fixedAction V G N τ w ∧
      ((E).2.val.1 x.base a τ).graph () x.fiber.snd.as.val y.fiber.snd.as.val := by
  have m := (P).fixed_push V G N A x τ
  exact ⟨actual_transport H p d M N τ x.fiber.fst.fst, m.2.1,
    (action_entry (base H p) (extra H p) τ _ _).mp m.2.2⟩

end SHIGURE.Reconstruction.Relative.FixedProblem
