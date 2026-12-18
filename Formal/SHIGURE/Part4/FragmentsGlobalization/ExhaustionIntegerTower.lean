import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionSurjective
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRealize
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRecovery

/-! # The primitive tower as integer-indexed cochains in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne Ariadne.LocalKernel
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) (P : Closed K) (H : Frame K R)

/-- The global relative complex in the conventions of Appendix C.4. -/
abbrev original := regrade.obj (P.relative H)

/-- The local relative complex in the same conventions. -/
abbrev piece (a : ℕ) := regrade.obj (stage c P H a)

/-- Projection from the original complex to each stage. -/
def project (a : ℕ) : original P H ⟶ piece c P H a :=
  regrade.map (atStage c P H a)

/-- Integer-linear transition. -/
def transition (a : ℕ) : piece c P H (a+1) ⟶ piece c P H a :=
  regrade.map (next c P H a)

/-- The cone equation used to compare with the shift kernel. -/
theorem project_transition (a : ℕ) :
    project c P H (a+1) ≫ transition c P H a = project c P H a :=
  (regrade.map_comp _ _).symm.trans (congrArg regrade.map (adjacent c P H a))

/-- All the transitions are degreewise onto. -/
theorem transition_onto (a : ℕ) (b : ℤ) :
    Function.Surjective ((transition c P H a).f b) :=
  regrade_onto (next c P H a) (onto c P H a) b

/-- In each degree a compatible family comes from a unique cochain
of the global relative complex. -/
theorem original_recovers (b : ℤ) :
    Recovers ((original P H).X b) (fun a => (piece c P H a).X b)
      (fun a => (transition c P H a).f b) (fun a => (project c P H a).f b) :=
  regrade_recovers _ _ _ _ (recovers c P H) b

end SHIGURE.Exhaustion
