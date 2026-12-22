import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMovingSolutions

/-! # Transport starting from a local record in Setting 22.4

## Implementation notes

The local pseudofunctor first assembles the supplied record. Its inverse
on objects is the inverse labeling, including for two isomorphic outputs
with different parameters. Its inverse on each comparison is assembly of
the raw graph. This identifies the action on *all* local outputs with
the output column of the typed transport. The same computation applies
inside both marked pullbacks of Construction 20.5.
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

/-- The inverse used by the local pseudofunctor is exactly the assembly
of raw comparison tables on the admitted subcategory. -/
theorem record_inverse (a : U) :
    ((D).record a).inverse = (d a).returnRecord (Q a) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply ObjectProperty.hom_ext
  exact (d a).exactRecords_inverse_map (Q a) f

/-- Act inside the local pseudofunctor, starting at any local name
passing the test. This includes records without a generating expression. -/
theorem actual_transport {a b : U} (τ : a ⟶ b) (x : (D).records a) :
    (((D).localRecords.changes.map τ.toLoc).toFunctor.obj x).obj =
      (localAction H p d τ).onData S.outputType x.obj := by
  let L := SyntaxTransport.movement (symbols H p) T (primitive H p)
  change (d b).labels.data _ (((T).map τ).obj ((d a).assembly.obj x.obj)) =
    (d b).labels.data _ ((L.raw τ).onData S.outputType ((d a).assembly.obj x.obj))
  exact congrArg ((d b).labels.data _)
    ((SyntaxTransport.meanings (symbols H p) T (primitive H p)).objects τ _)

/-- The local action on comparisons is exactly the comparison table
of the same record transport, evaluated at the assembled arrow. -/
theorem actual_comparison {a b : U} (τ : a ⟶ b) {x y : (D).records a} (f : x ⟶ y) :
    (((D).localRecords.changes.map τ.toLoc).toFunctor.map f).hom =
      (d b).reading.map (((T).map τ).map ((d a).assembly.map f.hom)) := by
  change (d b).reading.map (((T).map τ).map (((d a).exactRecords (Q a)).inverse.map f).hom) = _
  rw [RuleFields.exactRecords_inverse_map]

/-- The action actually used on a local candidate commutes with evaluation
of its entire parameterized tree. -/
theorem actual_candidate {a b : U} (τ : a ⟶ b) (x : (D).records a)
    (c : RuleCandidate ((d a).labels.view (Q a)).rules S.outputType)
    (hc : x.obj = c.eval) :
    (((D).localRecords.changes.map τ.toLoc).toFunctor.obj x).obj =
      ((localAction H p d τ).candidate c).eval := by
  rw [actual_transport, hc, RuleMap.eval_candidate]

/-- On a local solution the two actual push components are computed by
the primitive action on records and the independent graph on values. -/
theorem actual_push (x : ((D).evaluation A).Total) {a : U} (τ : x.base ⟶ a) :
    let y := push x τ
    y.fiber.fst.fst.obj =
        (localAction H p d τ).onData S.outputType x.fiber.fst.fst.obj ∧
      ((values H (ambient H p) (semantic H p)).2.val.1 x.base a τ).graph ()
        x.fiber.snd.as.val y.fiber.snd.as.val :=
  ⟨actual_transport H p d models τ x.fiber.fst.fst, (FunctionGraph.mem_iff _ _ _).mpr rfl⟩

end SHIGURE.Reconstruction.Relative.Problem
