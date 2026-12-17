import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorPath
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorBijective
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect

/-! # The old face comparisons after subdivision in Theorem 11.12 -/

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
variable (F : Factor R e) (H : Frame K R)

/-- The prescribed comparisons have the same target objects. -/
def comparison : ∀ f : (shape e K).F, Vertical (p ⋙ q) (F.objects ((shape e K).tgt f))
  | .inl f => H.compare f
  | .inr f => Empty.elim f

/-- The shifted paths align because the actual reference composites
and their specified comparisons have not changed. -/
def frame : Frame (shape e K) F.selection where
  bijective := F.bijective H
  compare := F.comparison H
  aligns := by
    rintro (f | f)
    · change p.map (F.selection.path ((insert e).path (K.left f)) ≫ arrow (H.compare f)) =
        p.map (F.selection.path ((insert e).path (K.right f)))
      rw [F.path_eq, F.path_eq]
      exact H.aligns f
    · exact Empty.elim f
  central := by
    rintro (f | f) a
    · exact H.central f a
    · exact Empty.elim f

/-- The original comparison survives as an actual vertical automorphism. -/
theorem compare_eq (f : K.F) :
    (F.frame H).compare (.inl f) = H.compare f := rfl

/-- Theorem 11.12 preserves the signed defect of every face, with no
coherence or fixed conditions on the original frame. -/
theorem delta_eq (f : K.F) :
    (F.frame H).delta (.inl f) = H.delta f := by
  symm
  refine (F.frame H).delta_unique (.inl f) (H.delta f) ?_
  change F.selection.path ((insert e).path (K.left f)) ≫ arrow (H.compare f) =
    F.selection.path ((insert e).path (K.right f)) ≫ R.act (H.delta f)
  rw [F.path_eq, F.path_eq]
  exact H.delta_spec f

end Factor

end SHIGURE.Ariadne.Subdivision
