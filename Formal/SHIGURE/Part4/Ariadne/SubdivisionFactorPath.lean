import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorFamily
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeWord

/-! # Reference paths through the subdivision in Theorem 11.12 -/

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

/-- Theorem 11.12, single-edge case. The chosen name uses the given
factorization, while every surviving name keeps its reference lift. -/
theorem word_eq (b : Edge V) : F.selection.path (word e b) = R.base b := by
  by_cases h : b = e
  · subst b
    rw [word_self]
    change (𝟙 (X e.1) ≫ F.selection.base (first e)) ≫ F.selection.base (second e) = R.base e
    rw [Category.id_comp, F.base_first, F.base_second, F.comp]
  · have hw : word e b = (keep e ⟨b, h⟩).2.2.toPath := word_other e ⟨b, h⟩
    rw [hw]
    exact (F.selection.path_edge (keep e ⟨b, h⟩).2.2).trans (F.base_keep ⟨b, h⟩)

/-- Theorem 11.12. Substituting the two factors at every occurrence
preserves the actual reference composite, including on old loops. -/
theorem path_eq (a : Path x y) : F.selection.path ((insert e).path a) = R.path a := by
  induction a with
  | nil => rfl
  | @cons y z a b ih =>
    rw [Substitute.path_cons, F.selection.path_comp]
    change F.selection.path ((insert e).path a) ≫ F.selection.path (word e ⟨y, z, b⟩) =
      R.path a ≫ R.base ⟨y, z, b⟩
    rw [ih, F.word_eq]

end Factor

end SHIGURE.Ariadne.Subdivision
