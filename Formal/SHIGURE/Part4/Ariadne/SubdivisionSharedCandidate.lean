import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedRead
import Formal.SHIGURE.Part4.Ariadne.ExposeCandidate

/-! # Candidate corrections for strict composition in §11.8, Theorem 11.12

## Implementation notes

The subdivided edge is always allowed, so every candidate survives on an
unsplit edge. Index its correction by the original name to compare both
functors in the same kernel group, as required by Theorem 11.9.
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

/-- Read the correction in the subdivided repair at the candidate corresponding to `d`. -/
def splitValue (d : L.Candidate) (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    R.A d.val.2.1 :=
  A.coord (candidate e L h d).val

/-- The contraction in Theorem 11.12 preserves every candidate correction for Theorem 11.9. -/
theorem shrink_value (d : L.Candidate) (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    Expose.value H L S d ((F.shrink L h S H).obj A) = F.splitValue L h S H d A :=
  F.shrink_keep L h S H A (remaining e L h d)

/-- The zero section gives the reverse comparison of candidate corrections in Theorem 11.9. -/
theorem insertZero_value (d : L.Candidate) (A : Repair H L S) :
    F.splitValue L h S H d ((F.insertZero L h S H).obj A) = Expose.value H L S d A :=
  F.insertZero_keep L h S H A (remaining e L h d)

/-- The strict pullback test for any permission set `P` checks exactly the forbidden
coordinates in the subdivided presentation, independently of the ambient scope `S`. -/
theorem allowed_split (P : Set L.Candidate)
    (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    A ∈ StrictPair.allowed (F.splitValue L h S H) P ↔
      ∀ d : (layout e L).Candidate, d ∉ scope e L h P → A.coord d.val = 0 := by
  constructor
  · intro ha b hb
    obtain ⟨d, rfl⟩ := (candidate e L h).surjective b
    exact ha d (mt (mem_scope e L h P d).mpr hb)
  · intro ha d hd
    exact ha (candidate e L h d) (mt (mem_scope e L h P d).mp hd)

end Factor

end SHIGURE.Ariadne.Subdivision
