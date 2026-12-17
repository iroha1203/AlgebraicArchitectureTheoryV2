import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearScalars
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordDifferential

/-! # Linearity of both factors in Theorem 11.12 -/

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
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]

/-- The first transport is linear by the chosen scalar action. -/
theorem left_smul (r : k) (a : R.A e.1) :
    F.rhoLeft (r • a) = r • F.rhoLeft a :=
  (F.middleLine k).symm.map_smul r a

variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

include lin in
/-- Lift the input through the first transport. The second transport
is then linear by the original edge law and the composition formula. -/
theorem right_smul (r : k) (a : F.Mid) :
    F.rhoRight (r • a) = r • F.rhoRight a := by
  obtain ⟨b,rfl⟩ := F.leftEquiv.surjective a
  change F.rhoRight (r • F.rhoLeft b) = r • F.rhoRight (F.rhoLeft b)
  have p : ∀ c, F.rhoRight (F.rhoLeft c) = R.edgeRho e c := F.rho_pair
  rw [← F.left_smul, p, p, lin]

include lin in
/-- The linearity input for Theorems 11.7 and 11.8 on the subdivided graph. -/
theorem linear (d : Edge (Node e)) (r : k) (a : F.selection.A d.1) :
    F.selection.edgeRho d (r • a) = r • F.selection.edgeRho d a := by
  rcases cases_edge e d with ⟨b, rfl⟩ | rfl | rfl
  · change F.selection.edgeRho (keep e b) (r • (show R.A b.val.1 from a)) =
      r • (show R.A b.val.2.1 from F.selection.edgeRho (keep e b) a)
    rw [F.rho_keep, F.rho_keep, lin]
  · exact F.left_smul k r a
  · exact F.right_smul k lin r a

end Factor

end SHIGURE.Ariadne.Subdivision
