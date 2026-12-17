import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairIso
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearScalars
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Complete reconstruction after subdivision in Theorem 11.12

## Implementation notes

Use the two independent choices of sections in (11.9). Pass through
the actual repairs so that the middle coordinate is literally the
first correction and all original automorphisms remain present.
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
open Assembly
universe o l
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (F : Factor R e)
  (C : J → Chart k L H)
  (pC : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cC : Closed.Covers (fun i => (C i).U))
  (N : J → Chart k (layout e L) (F.frame H))
  (pN : ∀ i j, j ≠ i → (N j).U.edges ⊆ (N i).O)
  (cN : Closed.Covers (fun i => (N i).U))
  (h : e ∈ L.always) (S : Set L.Candidate)

/-- Extending a pair of inverse functors by an unchanged factor
also gives strict cancellation on that product. -/
theorem prod_cancel {A B M : Type*} [Category A] [Category B] [Category M]
    {f : A ⥤ B} {g : B ⥤ A} (hg : f ⋙ g = 𝟭 _) :
    f.prod (𝟭 M) ⋙ g.prod (𝟭 M) = 𝟭 _ := by
  change (f ⋙ g).prod (𝟭 M) = _
  rw [hg]
  rfl

/-- Extract an old family and the single free middle correction
from an entire generated family of the subdivided presentation. -/
def unpack :
    Glue N (scope e L h S) ⥤ Glue C S × Codiscrete F.Mid :=
  Unify.recover N pN cN (scope e L h S) ⋙ F.pairForward L h S H ⋙
    (Unify.coordinates C pC S).prod (𝟭 _)

/-- Generate every subdivided family, with all its reidentifications,
from the old coordinates and the extra parameter. -/
def repack :
    Glue C S × Codiscrete F.Mid ⥤ Glue N (scope e L h S) :=
  (Unify.recover C pC cC S).prod (𝟭 _) ⋙ F.pairBackward L h S H ⋙
    Unify.coordinates N pN (scope e L h S)

end Factor

end SHIGURE.Ariadne.Subdivision
