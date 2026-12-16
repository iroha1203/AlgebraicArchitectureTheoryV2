import Formal.SHIGURE.Part4.Ariadne.LocalArrowGroupoid
import Formal.SHIGURE.Part4.Ariadne.LocalArrowTranslation
import Formal.SHIGURE.Part4.Ariadne.LocalArrowSquare

/-! # Comparing the two local groupoids of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W : Closed K} {H : Frame K R} {L : Layout K}
  {A A' A'' : LocalRepair H P U}

/-- Bijection on the actual comparison sets, including automorphisms. -/
def localReidentEquiv (A A' : LocalRepair H P U) :
    (A ⟶ A') ≃ (A.solve ⟶ A'.solve) where
  toFun := LocalReident.translate
  invFun := LocalReident.ofTranslation
  left_inv _ := LocalReident.ext fun _ => rfl
  right_inv _ := LocalTranslation.ext (Subtype.ext rfl)

/-- The comparison of a composite is the sum, in traversal order. -/
theorem LocalReident.vertex_comp (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).vertex = f.vertex + g.vertex := by
  apply Subtype.ext
  funext x
  change _ = f.vertex.val x + g.vertex.val x
  rw [add_comm]
  rfl

namespace LocalRepair
variable (H : Frame K R) (P U : Closed K)

/-- The coordinate functor on any closed part. -/
def solveFunctor : LocalRepair H P U ⥤ LocalSolution H P U where
  obj := LocalRepair.solve
  map := LocalReident.translate
  map_id _ := LocalTranslation.ext (Subtype.ext rfl)
  map_comp f g := LocalTranslation.ext (LocalReident.vertex_comp f g)

/-- Local coordinates recover both objects and all arrows. -/
theorem solve_isEquivalence : (solveFunctor H P U).IsEquivalence where
  full := ⟨fun {A B} => (localReidentEquiv A B).surjective⟩
  faithful := ⟨fun {A B} => (localReidentEquiv A B).injective⟩
  essSurj := ⟨fun a => ⟨a.realize, ⟨eqToIso a.solve_realize⟩⟩⟩

/-- The local version of Theorem 11.5 for the gluing problem (11.6). -/
def equivalence : LocalRepair H P U ≌ LocalSolution H P U := by
  letI := solve_isEquivalence H P U
  exact (solveFunctor H P U).asEquivalence

end LocalRepair

/-- Taking the inverse comparison negates all relative vertex coordinates. -/
theorem LocalReident.vertex_inv (f : A ⟶ A') :
    (CategoryTheory.inv f).vertex = -f.vertex := by
  have h := (LocalRepair.solveFunctor H P U).map_inv f
  exact (congrArg LocalTranslation.value h).trans (LocalTranslation.iso_inv_value _)

end SHIGURE.Ariadne
