import Formal.SHIGURE.Part4.Ariadne.RuleRecordGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules

/-! # Primitive rule parameters and semantic admissibility in Proposition 11.5a

## Implementation notes

A nullary expression supplies arbitrary functions and a label. Its domain
checks exactly the primitive conditions of the action theory. The semantic
subset is defined on all outputs before any expression is considered.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
open ConstrainedChanges

/-- A nullary constructor for families of operations with their presentation labels. -/
def shape : RuleShape where
  TypeName := Unit
  outputType := ()
  Rule := Unit
  arity _ := 0
  inputType _ _ := ()
  resultType _ := ()

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (W : Type s)

/-- The input parameter need not be equivariant, pinned, or satisfy the face Laws. -/
def rules : RuleData shape where
  Data _ := Record H L S W
  Parameter _ := Record H L S W
  domain _ := {x | Allowed H L S x.1.op}
  interpret _ x := x.val.1

/-- The independent semantic predicate of Definition 8.1. -/
def admissible : AdmissibleData (rules H L S W) := fun _ => {A | Allowed H L S A.op}

/-- The comparison groupoid at the output type is exactly the raw comparison groupoid. -/
def output : Groupoid ((rules H L S W).Data shape.outputType) :=
  recordGroupoid

attribute [local instance] output

/-- The full subgroupoid on all primitive successes, retaining the label. -/
abbrev Adm := AdmissibleGroupoid (rules H L S W) (admissible H L S W)

/-- The domain condition ensures local soundness of the constructor. -/
theorem sound : LocallySound (rules H L S W) (admissible H L S W) :=
  fun _ _ _ hd _ => hd

end ActionRule
end SHIGURE.Ariadne
