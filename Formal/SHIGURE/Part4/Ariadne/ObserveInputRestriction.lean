import Formal.SHIGURE.Part4.Ariadne.ObserveInputData
import Formal.SHIGURE.Part4.Ariadne.LocalKernelComplex

/-! # The restrictions of the differential and defect in Theorem 11.24 -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)

variable (h : ∀ x, read L R S U x ∈ permitted L R U A)

/-- Edge restriction corestricted to the permitted corrections on the observed piece. -/
def r1 : L.C1 R S →+ permitted L R U A :=
  (read L R S U).codRestrict _ h

/-- Relative restriction on faces. -/
abbrev r2 := LocalKernel.cut2 L.P U R

/-- The differential commutes because both paths of each observed face
stay in the closed piece, regardless of the size of the whole presentation. -/
theorem commutes (x : L.C1 R S) :
    r2 L R U (L.d1 R S x) = localD L R U A (r1 L R S U A h x) :=
  (LocalKernel.d1_cut L.P U R ⟨x.val,x.property.1⟩).symm

variable {R} (H : Frame K R)

/-- The retained defect is the original defect computed at the retained faces. -/
theorem defect (e : L.P.Fixed H) :
    r2 L R U (L.P.defect H e) = LocalKernel.defect L.P U H e := rfl

/-- This is also the local value directly extracted from the prescribed comparisons. -/
theorem defect_val (e : L.P.Fixed H) :
    (r2 L R U (L.P.defect H e)).val = U.delta H := rfl

end SHIGURE.Ariadne.Observation
