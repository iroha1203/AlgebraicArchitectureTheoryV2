import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairIso

/-! # Correction formulas for all expansions in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Read the contracted correction and the arbitrary first component
from the actual repair functor. -/
theorem pairForward_coord (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    ((F.pairForward L h S H).obj A).1.coord = F.collapse A.coord ∧
      ((F.pairForward L h S H).obj A).2.as = A.coord (first e) :=
  ⟨congrArg (fun a => a.h.val) ((F.solutionPair L h S H A.solve).1.solve_realize), rfl⟩

/-- Recover the entire expansion, including the unchanged edges. -/
theorem pairBackward_coord (A : Repair H L S) (a : F.Mid) :
    ((F.pairBackward L h S H).obj (A,⟨a⟩)).coord = F.expand A.coord a :=
  congrArg (fun b => b.h.val)
    (((F.solutionPair L h S H).symm (A.solve,⟨a⟩)).solve_realize)

/-- The two segment labels are exactly a and h minus its transport. -/
theorem pairBackward_segments (A : Repair H L S) (a : F.Mid) :
    let B := (F.pairBackward L h S H).obj (A,⟨a⟩)
    B.coord (first e) = a ∧ B.coord (second e) = A.coord e - F.rhoRight a := by
  dsimp only
  rw [F.pairBackward_coord]
  exact ⟨F.expand_first _ _, F.expand_second _ _⟩

end Factor

end SHIGURE.Ariadne.Subdivision
