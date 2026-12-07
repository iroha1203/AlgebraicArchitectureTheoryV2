import ScratchD3.ReaderSemanticHostV30
import Mathlib.CategoryTheory.Functor.Category

/-! # Whole polynomial path comparisons from the original functor-valued generators

The original vertex functors and native H squares form a quiver diagram in
the functor category. Paths.lift and Functor.flip supply all-path naturality
and every original comparison. The generic evaluation readout is proved
before actual models occur. Original relation/Execution proofs are reused
through the same generated reader equality from the separately checked prefix.
-/

universe q hq c hc d hd u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section AbstractPointwisePathFactory
variable {Q : Type q} [Quiver.{hq} Q] {C : Type c} [Category.{hc} C]
  {E : Type d} [Category.{hd} E]

/-- Evaluation at one abstract object commutes with the free-path factory.
Only the existing Paths.ext and generator readouts are used; no native model
or native path induction is introduced. -/
theorem pathsLift_flip_object (data : Q ⥤q (C ⥤ E)) (X : C) :
    (Paths.lift data).flip.obj X =
      Paths.lift {
        obj := fun v => (data.obj v).obj X
        map := fun {_ _} e => (data.map e).app X } := by
  refine Paths.ext_functor rfl ?_
  intro a b e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change ((Paths.lift data).map e.toPath).app X = _
  exact (congrArg (fun f : data.obj a ⟶ data.obj b => f.app X)
    (Paths.lift_toPath (C := C ⥤ E) data e)).trans
      (Paths.lift_toPath (C := E)
        ({ obj := fun v => (data.obj v).obj X
           map := fun {_ _} f => (data.map f).app X } : Q ⥤q E) e).symm

end AbstractPointwisePathFactory

end SHIGURE.ConstrainedChanges
end
