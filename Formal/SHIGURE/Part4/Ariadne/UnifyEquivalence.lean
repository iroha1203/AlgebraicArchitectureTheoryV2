import Formal.SHIGURE.Part4.Ariadne.UnifyInverse
import Formal.SHIGURE.Part4.Ariadne.UnifyObjects
import Formal.SHIGURE.Part4.Ariadne.UnifyMaps

/-! # The inverse functors of Theorem 11.7, equation (11.8) -/

noncomputable section
namespace SHIGURE.Ariadne.Unify
open Assembly Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
variable {S T : Set L.Candidate}
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
variable (S : Set L.Candidate)

/-- The unique gluing of all comparisons, including the automorphisms. -/
def fullyFaithful : (coordinates C outside S).FullyFaithful := by
  letI : (coordinates C outside S).Full := ⟨fun {_ _} => map_surjective C outside cover⟩
  letI : (coordinates C outside S).Faithful := ⟨fun {_ _} => map_injective C outside cover⟩
  exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _

include cover in
/-- Gluing is unique for actual operations and their lifts at every scope. -/
theorem bijective : Function.Bijective (coordinates C outside S).obj :=
  ⟨coordinates_injective C outside cover, coordinates_surjective C outside cover⟩

/-- Recover the unique actual repair and all comparison labels from (11.8). -/
def recover : Glue C S ⥤ Repair H L S :=
  inverse _ (bijective C outside cover S) (fullyFaithful C outside cover S)

/-- The composite on the original repair groupoid is the identity functor. -/
theorem coordinates_recover :
    coordinates C outside S ⋙ recover C outside cover S = 𝟭 _ :=
  comp_inverse _ (bijective C outside cover S) (fullyFaithful C outside cover S)

/-- Both the private coordinates and the original reidentifications are retained. -/
theorem recover_coordinates :
    recover C outside cover S ⋙ coordinates C outside S = 𝟭 _ :=
  inverse_comp _ (bijective C outside cover S) (fullyFaithful C outside cover S)

end SHIGURE.Ariadne.Unify
