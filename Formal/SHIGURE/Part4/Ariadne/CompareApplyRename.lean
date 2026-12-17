import Formal.SHIGURE.Part4.Ariadne.TowerRenameData
import Formal.SHIGURE.Part4.Ariadne.CompareApplyRaised

/-! # Applying Theorem 11.22 after a typed change of names -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n' u' v' r' s'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {W : Type u'} [Quiver.{v'} W] {J : Cells.{u',v',s',r'} W}
  {Z : W → E} {Q : Selection p q Z} {G : Frame J Q}
  {C : Rename.Comparison G H} {M : Layout J} {L : Layout K}
  {T : Triple p q p' q' X Y}
variable (D₀ : Relabel.Marking C M L) (S : Set M.Candidate) (h : Preserves T H H')

open HomologicalComplex

/-- The strict bijections of Theorem 11.9 yield an equivalence. -/
theorem relabel_equivalence : (Relabel.forward D₀ S).IsEquivalence where
  full := (Relabel.fullyFaithful D₀ S).full
  faithful := (Relabel.fullyFaithful D₀ S).faithful
  essSurj := ⟨fun a => ⟨(Relabel.objects D₀ S).symm a,
    ⟨eqToIso ((Relabel.objects D₀ S).apply_symm_apply a)⟩⟩⟩

/-- Compare on the common presentation and then undo the identification
of names on the source. Only the actual defect needs to be closed. -/
theorem Preserves.renamed_equivalence (e : L.P.Fixed H) (e' : L.P.Fixed H')
    (z : H.Coherent)
    (low : IsIso (homologyMap (h.raised L (Relabel.scope D₀ S)) 0) ∧
      IsIso (homologyMap (h.raised L (Relabel.scope D₀ S)) 1) ∧
      Mono (homologyMap (h.raised L (Relabel.scope D₀ S)) 2)) :
    (h.renamed D₀ S).IsEquivalence := by
  letI := relabel_equivalence D₀ S
  letI := h.raised_equivalence L (Relabel.scope D₀ S) e e' z low
  unfold Preserves.renamed
  infer_instance

end SHIGURE.Ariadne.TowerMap
