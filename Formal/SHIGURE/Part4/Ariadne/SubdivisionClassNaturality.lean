import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassOne
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassTwo

/-! # Compatibility of class projection with permission enlargement in Theorem 11.12 -/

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
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)

variable (H : Frame K R) {T : Set L.Candidate} (i : S ⊆ T)

/-- The acting group comparison respects permission enlargement
on every difference class. -/
theorem oneEquiv_inc (a : (layout e L).H1 (scope e L h S) (F.frame H)) :
    F.oneEquiv L h T H ((layout e L).incH1 (F.frame H) (scope_mono e L h i) a) =
      L.incH1 H i (F.oneEquiv L h S H a) :=
  QuotientAddGroup.induction_on a fun _ => rfl

/-- Enlarging permissions commutes with the comparison on the entire
obstruction group, whether or not the enlargement kills the given class. -/
theorem twoEquiv_inc (a : (layout e L).H2 (scope e L h S) (F.frame H)) :
    F.twoEquiv L h T H ((layout e L).incH2 (F.frame H) (scope_mono e L h i) a) =
      L.incH2 H i (F.twoEquiv L h S H a) :=
  QuotientAddGroup.induction_on a fun _ => rfl

end Factor

end SHIGURE.Ariadne.Subdivision
