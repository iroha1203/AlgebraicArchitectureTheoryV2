import Formal.SHIGURE.Part4.Ariadne.UnifyEquivalence
import Formal.SHIGURE.Part4.Ariadne.UnifyScope

/-! # Naturality of recovery under scope enlargement in (11.8) -/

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

/-- Transport a commuting square through strict inverses, without changing
the comparison at either end. -/
theorem through_inverse {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {f : A ⥤ B} {g : C ⥤ D} {u : B ⥤ A} {v : D ⥤ C} {i : A ⥤ C} {j : B ⥤ D}
    (h : f ⋙ j = i ⋙ g) (hu : u ⋙ f = 𝟭 _) (hv : g ⋙ v = 𝟭 _) :
    j ⋙ v = u ⋙ i := by
  calc
    j ⋙ v = (u ⋙ f) ⋙ j ⋙ v := by rw [hu]; rfl
    _ = u ⋙ (f ⋙ j) ⋙ v := rfl
    _ = u ⋙ (i ⋙ g) ⋙ v := by rw [h]
    _ = u ⋙ i ⋙ (g ⋙ v) := rfl
    _ = u ⋙ i := by rw [hv]; rfl

/-- Widening after decoding agrees with directly decoding at the enlarged scope. -/
theorem recover_natural (h : S ⊆ T) :
    widen C h ⋙ recover C outside cover T =
      recover C outside cover S ⋙ repairInclusion L H h :=
  through_inverse (coordinates_natural C outside h)
    (recover_coordinates C outside cover S) (coordinates_recover C outside cover T)

end SHIGURE.Ariadne.Unify
