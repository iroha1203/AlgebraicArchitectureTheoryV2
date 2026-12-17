import Formal.SHIGURE.Part4.Ariadne.FreezeSupportKernel
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The reidentification parameters lost under scope freezing -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- Read a change of labels only at newly frozen edges. -/
def observed (S T : Set L.Candidate) : L.C0 R T →+ L.C1 R T :=
  (retain L R T (frozen L S T)).comp (L.d0 R T)

/-- Keeping the frozen values unchanged is the exact condition for
the vertex parameter itself to come from the smaller scope. -/
theorem observed_kernel : (observed L R S T).ker = (L.inc0 R i).range := by
  ext b
  change retain L R T (frozen L S T) (L.d0 R T b) = 0 ↔ _
  rw [retain_zero L R i]
  constructor
  · exact lift_vertex L R i b
  · rintro ⟨c,rfl⟩
    exact ⟨L.d0 R S c,rfl⟩

/-- The parameter quotient following Theorem 11.23 is the group of
changes on the newly frozen edges realizable by a vertex cochain. -/
def parameters :
    (L.C0 R T ⧸ (L.inc0 R i).range) ≃+ (observed L R S T).range :=
  (QuotientAddGroup.quotientAddEquivOfEq (observed_kernel L R i).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (observed L R S T))

/-- Evaluate this comparison at an actual reidentification parameter. -/
theorem parameters_apply (b : L.C0 R T) :
    (parameters L R i (QuotientAddGroup.mk b)).val =
      retain L R T (frozen L S T) (L.d0 R T b) := rfl

end SHIGURE.Ariadne.Freeze
