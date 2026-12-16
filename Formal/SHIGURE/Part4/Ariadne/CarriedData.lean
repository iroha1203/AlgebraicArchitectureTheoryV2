import Formal.SHIGURE.Part4.Ariadne.FromActionEquivalence
import Formal.SHIGURE.Part4.Ariadne.MovedCompletion
import Formal.SHIGURE.Part4.Ariadne.MovedConstruction
import Formal.SHIGURE.Part4.Ariadne.MovedEquivalence

/-! # Transported regular operations in the last paragraph of Proposition 11.5a

## Implementation notes

The original functions and each change of origin come from the actual
conditional change family. We conjugate the functions first, without
assuming any equation for their values at zero. The physical diagram
uses the very same vertex change.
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
open CategoryTheory.Limits SemanticChanges ConstrainedChanges
attribute [local instance] output

namespace Carried

/-- The actual conditional fiber retaining all changes of vertex coordinates. -/
abbrev Recorded (H : Frame K R) (L : Layout K) (S : Set L.Candidate) := Family H L S R.C0

/-- Read the stored operation before the coordinate change. -/
def original (A : Recorded H L S) : ActiveOps R.A := A.fst.fst.obj.op

/-- All of the original primitive tests hold before changing presentation. -/
theorem allowed (A : Recorded H L S) : Allowed H L S (original A) := accepted A.fst.fst

/-- The specified change of origin at all vertices. -/
def shift (A : Recorded H L S) : R.C0 := A.fst.fst.obj.label

/-- The fixed identification is the inverse change on the retained vertices. -/
def alpha (A : Recorded H L S) (x : L.P.Point) : R.A x.val := -shift A x.val

/-- Change both endpoints of each actual operation. -/
def displayed (A : Recorded H L S) : ActiveOps R.A :=
  fun e b => original A e (b - shift A e.1) + shift A e.2.1

/-- The original comparison of the regular operations. -/
def comparison {A B : Recorded H L S} (f : A ⟶ B) : RegularMap R (original A) (original B) :=
  f.fst.fst.hom.raw

/-- Conjugate the comparison using the same source and target records. -/
def gamma {A B : Recorded H L S} (f : A ⟶ B) (x : V) (b : R.A x) : R.A x :=
  (comparison f).app x (b - shift A x) + shift B x

/-- The physical repair with the indicated change of presentation. -/
def triple (A : Recorded H L S) : Moved H L S :=
  ((recordedRecovery H L S).functor.obj A).moveRecord (shift A)

end Carried
end ActionRule
end SHIGURE.Ariadne
