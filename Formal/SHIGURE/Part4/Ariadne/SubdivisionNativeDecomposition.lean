import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeSquares
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeRetract
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeContract

/-! # Native direct sum and cohomology invariance in Theorem 11.12 -/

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

/-- The relative complex with a subdivided edge is the biproduct of
the old complex and the two-term identity complex. The bicone uses
the new complex itself and its concrete projection and inclusion maps. -/
def directSum :
    ((layout e L).scopedComplex (F.frame H) (scope e L h S)) ≅
      (L.scopedComplex H S) ⊞ (Split.disk (ULift.{max u v s r t} F.Mid)) :=
  Limits.biprod.uniqueUpToIso _ _ (F.coordinates L h S H).bilimit

/-- The contraction inserts zero in the extra coordinate on the
return trip, and the identity differential contracts the complement. -/
def deformation :
    HomotopyEquiv ((layout e L).scopedComplex (F.frame H) (scope e L h S))
      (L.scopedComplex H S) :=
  (F.coordinates L h S H).retract (Split.contract _)

/-- Theorem 11.12. The very same projection induces an isomorphism
on all relative cohomology groups, including degree three. -/
def cohomology (i : ℕ) :
    ((layout e L).scopedComplex (F.frame H) (scope e L h S)).homology i ≅
      (L.scopedComplex H S).homology i :=
  (F.deformation L h S H).toHomologyIso i

end Factor

end SHIGURE.Ariadne.Subdivision
