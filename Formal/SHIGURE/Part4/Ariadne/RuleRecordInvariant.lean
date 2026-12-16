import Formal.SHIGURE.Part4.Ariadne.RuleRecordPinned
import Formal.SHIGURE.Part4.Ariadne.RuleRecordRules
import Formal.SHIGURE.Part4.Ariadne.RuleRecordTransport

/-! # Admissibility is invariant on the raw action groupoid of Proposition 11.5a -/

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
attribute [local instance] output

/-- Each independent primitive test transports along the comparison. -/
theorem Comparison.allowed {A B : Record H L S W} (f : Comparison A B)
    (a : Allowed H L S A.op) : Allowed H L S B.op :=
  ⟨f.equivariant a.equivariant, f.laws a.laws, f.pinned a.pinned⟩

/-- Definition 8.1 comparison invariance, including comparisons with untested outputs. -/
theorem invariant (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (W : Type s) :
    ComparisonInvariant (rules H L S W) (admissible H L S W) := by
  intro A B f
  exact ⟨Comparison.allowed f, Comparison.allowed (Comparison.reverse f)⟩

/-- Read the underlying admissibility proof without reference to a generating expression. -/
theorem accepted (A : Adm H L S W) : Allowed H L S A.obj.op := A.property

/-- Exactly the primitive comparisons on accepted outputs are retained. -/
def comparisonEquiv (A B : Adm H L S W) :
    (A ⟶ B) ≃ {f : RegularMap R A.obj.op B.obj.op // f.Pointed L} where
  toFun f := (Comparison.pointedEquiv (A := A.obj) (B := B.obj) (accepted A) (accepted B)) f.hom
  invFun g := ObjectProperty.homMk
    ((Comparison.pointedEquiv (A := A.obj) (B := B.obj) (accepted A) (accepted B)).symm g)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The comparison on the actual target models, with all components retained. -/
def targetIso {A B : Adm H L S W} (f : A ⟶ B) :
    (accepted A).target ≅ (accepted B).target :=
  RegularMap.modelIso (accepted A).equivariant (accepted A).laws
    (accepted B).equivariant (accepted B).laws (comparisonEquiv A B f).val

/-- The comparison square of changes includes the source identification. -/
theorem state_square {A B : Adm H L S W} (f : A ⟶ B)
    (i : Active.initialModel H ≅ Active.initialModel H) :
    (accepted A).change ≫ (targetIso f).hom = i.hom ≫ (accepted B).change :=
  Active.state_square _ _ _ _

end ActionRule
end SHIGURE.Ariadne
