import Formal.SHIGURE.Part4.Ariadne.TowerRepairAction

/-! # Reading the cochain comparison on actual repairs in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H')

/-- Solving before or after comparing gives the same functor, including
all translations with zero differential. -/
theorem Preserves.solve :
    h.repairs L S ⋙ solveFunctor H' L S = solveFunctor H L S ⋙ h.solutions L S := by
  rw [Preserves.repairs, Functor.assoc, Functor.assoc, realize_solve_id,
    Functor.comp_id]

/-- Extracting the edge cochain of the compared object. -/
theorem Preserves.solve_edge (a : Repair H L S) :
    ((h.repairs L S).obj a).solve.h = scoped1 L S T R R' a.solve.h :=
  congrArg Solution.h ((h.solutions L S).obj a.solve).solve_realize

/-- Extracting the vertex cochain of the compared arrow. -/
theorem Preserves.solve_vertex {a b : Repair H L S} (g : a ⟶ b) :
    ((h.repairs L S).map g).translate.b = h.scoped0 L S g.translate.b := rfl

/-- The action on actual objects is degree one of the native lifted map. -/
theorem Preserves.read_one (a : Repair H L S) :
    ((h.raised L S).f 1 (ULift.up (ULift.up a.solve.h))).down.down =
      ((h.repairs L S).obj a).solve.h :=
  (h.solve_edge L S a).symm

/-- The action on every reidentification is degree zero of the same map. -/
theorem Preserves.read_zero {a b : Repair H L S} (g : a ⟶ b) :
    ((h.raised L S).f 0 (ULift.up (ULift.up g.translate.b))).down.down =
      ((h.repairs L S).map g).translate.b := rfl

end SHIGURE.Ariadne.TowerMap
