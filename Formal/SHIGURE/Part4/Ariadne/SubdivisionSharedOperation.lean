import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedRead

/-! # Actual shared operations and lifts in Theorem 11.12 (§11.8)

The shared edges lie in `Rest e`, so they retain their original
operations and reference lifts. Recover each chosen lift from its
correction, then use the factorization of Definition 11.4.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Theorem 11.12. On an unsplit edge the contracted correction
recovers the very lift chosen in the subdivided repair. -/
theorem shrink_keep_lift (A : Repair (F.frame H) (layout e L) (scope e L h S)) (d : Rest e) :
    ((F.shrink L h S H).obj A).lift d.val = A.lift (keep e d) := by
  refine (((F.shrink L h S H).obj A).newLift_coord d.val).symm.trans
    (Eq.trans ?_ (A.newLift_coord (keep e d)))
  exact congrArg (fun c : R.A d.val.2.1 => R.iota c * R.lift d.val)
    (F.shrink_keep L h S H A d)

/-- Theorem 11.12. Contraction preserves the actual arrow read
by an external presentation on each shared edge. -/
theorem shrink_keep_op (A : Repair (F.frame H) (layout e L) (scope e L h S)) (d : Rest e) :
    ((F.shrink L h S H).obj A).op d.val = A.op (keep e d) := by
  refine (((F.shrink L h S H).obj A).factor d.val).trans
    (Eq.trans ?_ (A.factor (keep e d)).symm)
  exact congrArg (fun a : Vertical (p ⋙ q) (X d.val.2.1) => R.original d.val ≫ arrow a)
    (F.shrink_keep_lift L h S H A d)

/-- Theorem 11.12. Inserting a zero first correction leaves the
chosen lift on every unsplit edge available for strict gluing. -/
theorem insertZero_keep_lift (A : Repair H L S) (d : Rest e) :
    ((F.insertZero L h S H).obj A).lift (keep e d) = A.lift d.val := by
  refine (((F.insertZero L h S H).obj A).newLift_coord (keep e d)).symm.trans
    (Eq.trans ?_ (A.newLift_coord d.val))
  exact congrArg (fun c : R.A d.val.2.1 => R.iota c * R.lift d.val)
    (F.insertZero_keep L h S H A d)

/-- Theorem 11.12. The reverse functor realizes the original
operation on each edge eligible for sharing. -/
theorem insertZero_keep_op (A : Repair H L S) (d : Rest e) :
    ((F.insertZero L h S H).obj A).op (keep e d) = A.op d.val := by
  refine (((F.insertZero L h S H).obj A).factor (keep e d)).trans
    (Eq.trans ?_ (A.factor d.val).symm)
  exact congrArg (fun a : Vertical (p ⋙ q) (X d.val.2.1) => R.original d.val ≫ arrow a)
    (F.insertZero_keep_lift L h S H A d)

end Factor

end SHIGURE.Ariadne.Subdivision
