import Formal.SHIGURE.Part4.Ariadne.UnifyProject
import Formal.SHIGURE.Part4.Ariadne.AssemblyScope

/-! # One generation for all permissions in (11.8) -/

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

/-- Enlarging a scope only weakens the zero tests on already recorded public values. -/
def widen (h : S ⊆ T) : Glue C S ⥤ Glue C T where
  obj a :=
    { point := a.point
      allowed := fun i => (C i).allowed_mono h _ (a.allowed i)
      agree := a.agree }
  map f := { part := f.part, agree := f.agree }
  map_id _ := Assembly.Arrow.ext fun _ => rfl
  map_comp _ _ := Assembly.Arrow.ext fun _ => rfl

/-- Both routes preserve the local points and the original arrows. -/
theorem coordinates_natural (h : S ⊆ T) :
    coordinates C outside S ⋙ widen C h =
      repairInclusion L H h ⋙ coordinates C outside T := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end SHIGURE.Ariadne.Unify
