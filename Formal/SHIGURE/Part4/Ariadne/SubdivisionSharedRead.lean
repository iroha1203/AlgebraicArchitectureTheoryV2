import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivNatural
import Formal.SHIGURE.Part4.Ariadne.ExposeForward

/-! # Shared projections for subdivision in Theorem 11.12

## Implementation notes

Index the shared edges by arbitrary maps to `Rest e`; this is the
condition that the subdivided edge is not shared. Every old vertex
may be shared, including the two endpoints. Reading the inserted
vertex or either segment is excluded by these index types.
 -/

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

/-- Contraction keeps the correction on each unsplit edge. -/
theorem shrink_keep (A : Repair (F.frame H) (layout e L) (scope e L h S)) (d : Rest e) :
    ((F.shrink L h S H).obj A).coord d.val = A.coord (keep e d) :=
  (congrFun (F.pairForward_coord L h S H A).1 d.val).trans
    (F.collapse_keep A.coord d)

/-- The zero section keeps these very same corrections. -/
theorem insertZero_keep (A : Repair H L S) (d : Rest e) :
    ((F.insertZero L h S H).obj A).coord (keep e d) = A.coord d.val :=
  congrFun (F.pairBackward_coord L h S H A 0) (keep e d)

universe l o
variable {U : Type l} {N : Type o} (a : U → Rest e) (b : N → V)

/-- The new shared functor reads all the original shared names. -/
def sharedRead :
    Repair (F.frame H) (layout e L) (scope e L h S) ⥤
      Expose.Reading (∀ u, R.A (a u).val.2.1) (∀ n, Vertical p (X (b n))) :=
  Expose.read (fun u => keep e (a u)) (fun n => Node.old (b n))
    (F.frame H) (layout e L) (scope e L h S)

/-- The first strict equality of shared functors in Theorem 11.9. -/
theorem shrink_shared :
    F.shrink L h S H ⋙ Expose.read (fun u => (a u).val) b H L S =
      F.sharedRead L h S H a b :=
  Expose.reading_ext (fun A => funext fun u => F.shrink_keep L h S H A (a u))
    (fun _ _ _ => rfl)

/-- The inverse direction also commutes strictly on objects and arrows. -/
theorem insertZero_shared :
    F.insertZero L h S H ⋙ F.sharedRead L h S H a b =
      Expose.read (fun u => (a u).val) b H L S :=
  Expose.reading_ext (fun A => funext fun u => F.insertZero_keep L h S H A (a u))
    (fun _ _ _ => rfl)

end Factor

end SHIGURE.Ariadne.Subdivision
