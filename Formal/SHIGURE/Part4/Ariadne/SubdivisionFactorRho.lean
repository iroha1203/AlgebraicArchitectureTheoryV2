import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorPath

/-! # Compatibility with subdivision of transport in Theorem 11.12 -/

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

/-- The transport on each old path is unchanged. This compares the
actual kernel elements by their action on the substituted composite. -/
theorem rho_eq (a : Path x y) (b : R.A x) :
    F.selection.rho ((insert e).path a) b = R.rho a b := by
  symm
  refine F.selection.rho_unique ((insert e).path a) b (c := R.rho a b) ?_
  rw [F.path_eq]
  exact R.rho_spec a b

/-- The actual kernel homomorphism along an unchanged edge agrees
with the original one even for parallel arrows. -/
theorem rho_keep (a : Rest e) (b : R.A a.val.1) :
    F.selection.edgeRho (keep e a) b = R.edgeRho a.val b := by
  symm
  refine F.selection.rho_unique (keep e a).2.2.toPath b (c := R.edgeRho a.val b) ?_
  rw [F.selection.path_edge]
  exact R.edge_spec a.val b

/-- Formula (11.1) for the two factors of the chosen edge, now in
the additive groups used by the relative differentials. -/
theorem rho_pair (b : R.A e.1) :
    F.selection.edgeRho (second e) (F.selection.edgeRho (first e) b) =
      R.edgeRho e b := by
  have h := F.rho_eq e.2.2.toPath b
  change F.selection.rho ((Path.nil).comp (word e e)) b = _ at h
  rw [word_self, Selection.rho_comp, Selection.rho_nil] at h
  exact (F.selection.rho_comp (first e).2.2.toPath (second e).2.2.toPath b).symm.trans h

end Factor

end SHIGURE.Ariadne.Subdivision
