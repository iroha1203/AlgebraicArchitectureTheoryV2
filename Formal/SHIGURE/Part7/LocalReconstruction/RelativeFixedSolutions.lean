import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTransportGraphs

/-! # Moving solutions with an additional fixed part (Theorem 22.5)

## Implementation notes

Read the evaluation on the enlarged records. The fixed identification
can affect the evaluation, even when the record and the ordinary
endpoint are unchanged. Use the input unit to inspect the actual
comparison after the change of base.
-/

noncomputable section

universe b h v u w m k r s t z l n i j p q e f

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  {K : Pseudofunctor (LocallyDiscrete U) Cat.{s,t}}
  (restrict : FamilyComparison R.changes K)
  (diagram : FamilyComparison (terminalGroupoidFamily (B := U)) K)
  (N : ∀ a : U, Row.{t,s,p,q} (K.obj ⟨a⟩))

local notation "D" => P.withFixed restrict diagram N

variable (A : Evaluation.{b,h,v,max u s,w,m,k} (R.withFixed restrict diagram))

/-- Simultaneous transport of the underlying record, its fixed identification
and its value at every local solution. -/
theorem fixed_push (x : ((D).evaluation A).Total) {a : U} (τ : x.base ⟶ a) :
    let c := x.fiber.fst.fst
    let y := push x τ
    y.fiber.fst.fst.fst = (P.localRecords.changes.map τ.toLoc).toFunctor.obj c.fst ∧
      y.fiber.fst.fst.iso = P.fixedAction restrict diagram N τ c ∧
      (valueGraph A τ).graph () x.fiber.snd.as.val y.fiber.snd.as.val :=
  ⟨rfl, (P.fixed_transport restrict diagram N τ x.fiber.fst.fst).2,
    rfl⟩

/-- An equality unit on the original record suffices to commute with
transport on the entire solution, including its two identifications. -/
theorem fixed_read_push (x : A.Total) {a : U} (τ : x.base ⟶ a)
    (h : ∃ e : x.fiber.fst.fst.fst = (P.record x.base).inverse.obj
          ((P.record x.base).functor.obj x.fiber.fst.fst.fst),
      (P.record x.base).unit.app x.fiber.fst.fst.fst = eqToHom e) :
    ((D).total A).obj (push x τ) = push (((D).total A).obj x) τ :=
  (D).total_push_eq A x τ (P.fixed_naturality restrict diagram N τ x.fiber.fst.fst h)

variable {Y : Type e} [Category.{f} Y] (L : U ≌ Y)

/-- The final functor in (22.4) uses the actual fixed action along the
input unit. Its value is read from that same column of the graph. -/
theorem fixed_final (x : A.Total) :
    let z := ((D).total A).obj x
    let c := z.fiber.fst.fst
    let y := ((D).reading A L).obj x
    let τ := L.unit.app x.base
    y.fiber.fst.fst.fst = (P.localRecords.changes.map τ.toLoc).toFunctor.obj c.fst ∧
      y.fiber.fst.fst.iso = P.fixedAction restrict diagram N τ c ∧
      (valueGraph A τ).graph () z.fiber.snd.as.val y.fiber.snd.as.val :=
  P.fixed_push restrict diagram N A (((D).total A).obj x) (L.unit.app x.base)

/-- The same identification and value formulas at every solution over
the new input category, including objects outside the literal image. -/
theorem fixed_local (z : (D).Local A L) {a : Y} (σ : z.base ⟶ a) :
    let c := z.fiber.fst.fst
    let y := push z σ
    let τ := L.inverse.map σ
    y.fiber.fst.fst.fst = (P.localRecords.changes.map τ.toLoc).toFunctor.obj c.fst ∧
      y.fiber.fst.fst.iso = P.fixedAction restrict diagram N τ c ∧
      (valueGraph A τ).graph () z.fiber.snd.as.val y.fiber.snd.as.val :=
  P.fixed_push restrict diagram N A ⟨L.inverse.obj z.base, z.fiber⟩ (L.inverse.map σ)

end Presentation

end SHIGURE.Reconstruction.Relative
