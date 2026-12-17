import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorRho
import Formal.SHIGURE.Part4.Ariadne.AdjustmentEdge

/-! # Corrected operations along old paths in Theorem 11.12 -/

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
variable (F : Factor R e)

/-- The correction on a substituted path is the transported sum of
the contracted labels on the original path. -/
theorem T_eq (h : F.selection.C1) (a : Path x y) :
    F.selection.T h ((insert e).path a) = R.T (F.collapse h) a := by
  induction a with
  | nil => rfl
  | @cons y z a b ih =>
    have hb := F.rho_eq b.toPath (R.T (F.collapse h) a)
    change F.selection.rho (Path.nil.comp (word e ⟨y, z, b⟩)) _ = _ at hb
    rw [Path.nil_comp] at hb
    rw [Substitute.path_cons, F.selection.T_comp, ih]
    exact congrArg (fun c : R.A z => c + F.collapse h ⟨y, z, b⟩) hb

/-- Contraction preserves the actual corrected composite on every
old path, including loops with repeated visits to the split edge. -/
theorem adjusted_eq (h : F.selection.C1) (a : Path x y) :
    Operations.path (F.selection.adjusted h) ((insert e).path a) =
      Operations.path (R.adjusted (F.collapse h)) a := by
  rw [F.selection.adjusted_path, F.path_eq, F.T_eq]
  exact (R.adjusted_path (F.collapse h) a).symm

end Factor

end SHIGURE.Ariadne.Subdivision
