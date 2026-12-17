import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedUnit
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedCandidate
import Formal.SHIGURE.Part4.Ariadne.StrictPairEquivalence

/-! # Strict external composition for every scope in Theorem 11.12 -/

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

universe l o
variable {U : Type l} {N : Type o} (a : U → Rest e) (b : N → V)

/-- Keep the external groupoid and its own permissions fixed.
Theorem 11.9 applies even if either set of permitted repairs is empty. -/
def externalEquivalence {J : Type*} [Groupoid J] {I : Type*}
    {A : I → Type*} [∀ d, Zero (A d)]
    (γ : J ⥤ Expose.Reading (∀ u, R.A (a u).val.2.1) (∀ n, Vertical p (X (b n))))
    (v : ∀ d, J → A d) (P : Set L.Candidate) (T : Set I) :
    StrictPair.Pair (F.sharedRead L h S H a b) γ
        (StrictPair.allowed (F.splitValue L h S H) P) (StrictPair.allowed v T) ≌
      StrictPair.Pair (Expose.read (fun u => (a u).val) b H L S) γ
        (StrictPair.allowed (Expose.value H L S) P) (StrictPair.allowed v T) :=
  StrictPair.equivalence (F.shrink L h S H) (F.insertZero L h S H)
    (F.shrink_shared L h S H a b) (F.insertZero_shared L h S H a b)
    (F.restore L h S H).symm (eqToIso (F.insertZero_shrink L h S H))
    (F.shared_unit L h S H a b) (F.shared_counit L h S H a b)
    _ _ (F.shrink_value L h S H) (F.insertZero_value L h S H) γ v P T

end Factor

end SHIGURE.Ariadne.Subdivision
