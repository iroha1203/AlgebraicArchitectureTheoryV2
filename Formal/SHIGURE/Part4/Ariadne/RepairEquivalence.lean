import Formal.SHIGURE.Part4.Ariadne.RepairArrows
import Formal.SHIGURE.Part4.Ariadne.RepairGroupoid
import Formal.SHIGURE.Part4.Ariadne.RepairTranslation
import Mathlib.CategoryTheory.Equivalence

/-! # The groupoid equivalence of Theorem 11.5

## Implementation notes

The functor to solutions reads off the actual automorphisms at
vertices. We prove bijectivity on each hom set and on objects
separately before obtaining the categorical equivalence. In particular,
the construction does not require a base solution.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

/-- Mutual recovery on arrows with any fixed pair of endpoints. -/
def reidentEquiv (A B : Repair H L S) : (A ⟶ B) ≃ (A.solve ⟶ B.solve) where
  toFun := Reident.translate
  invFun := Reident.ofTranslation
  left_inv _ := Reident.ext fun _ => rfl
  right_inv _ := Translation.ext (Subtype.ext rfl)

/-- Project a composition of actual vertex automorphisms to an additive sum. -/
theorem Reident.vertex_comp {A B C : Repair H L S} (f : A ⟶ B) (g : B ⟶ C) :
    Reident.vertex (f ≫ g) = Reident.vertex f + Reident.vertex g := by
  funext x
  rw [Pi.add_apply, add_comm]
  rfl

/-- Reading off both sets of coordinates preserves identities and composition. -/
def solveFunctor (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Repair H L S ⥤ Solution H L S where
  obj := Repair.solve
  map := Reident.translate
  map_id _ := Translation.ext (Subtype.ext rfl)
  map_comp f g := Translation.ext (Subtype.ext (Reident.vertex_comp f g))

/-- The coordinate functor is an equivalence, including all automorphism groups. -/
theorem solve_isEquivalence (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    (solveFunctor H L S).IsEquivalence where
  full := ⟨fun {A B} => (reidentEquiv A B).surjective⟩
  faithful := ⟨fun {A B} => (reidentEquiv A B).injective⟩
  essSurj := ⟨fun A => ⟨A.realize, ⟨eqToIso A.solve_realize⟩⟩⟩

/-- The equivalence of groupoids in Theorem 11.5. -/
def solutionEquivalence (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Repair H L S ≌ Solution H L S :=
  letI := solve_isEquivalence H L S
  (solveFunctor H L S).asEquivalence

end SHIGURE.Ariadne
