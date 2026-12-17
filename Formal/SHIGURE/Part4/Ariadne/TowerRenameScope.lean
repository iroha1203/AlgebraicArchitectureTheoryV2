import Formal.SHIGURE.Part4.Ariadne.TowerRenameData

/-! # Naturality in permission sets after typed identification -/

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

variable {S} {S' : Set M.Candidate}

/-- The renamed candidates respect enlargement of permissions. -/
theorem scope_mono (a : S ⊆ S') : Relabel.scope D₀ S ⊆ Relabel.scope D₀ S' :=
  Set.preimage_mono a

/-- Both routes use the same vertex isomorphisms and the same corrections. -/
theorem rename_natural (a : S ⊆ S') :
    repairInclusion M G a ⋙ Relabel.forward D₀ S' =
      Relabel.forward D₀ S ⋙ repairInclusion L H (scope_mono D₀ a) := rfl

/-- A tower map preceded by a typed identification compares all scopes
with the same operation and vertex formulas. -/
theorem Preserves.renamed_natural (a : S ⊆ S') :
    repairInclusion M G a ⋙ h.renamed D₀ S' =
      h.renamed D₀ S ⋙ repairInclusion L H' (scope_mono D₀ a) := by
  rw [Preserves.renamed, Preserves.renamed, ← Functor.assoc,
    rename_natural, Functor.assoc, h.repairs_natural L _ (scope_mono D₀ a), Functor.assoc]

/-- The change of names cancels on returning to the common presentation. -/
theorem Preserves.renamed_cancel :
    Relabel.backward D₀ S ⋙ h.renamed D₀ S = h.repairs L (Relabel.scope D₀ S) := by
  rw [Preserves.renamed, ← Functor.assoc, Relabel.backward_forward, Functor.id_comp]

end SHIGURE.Ariadne.TowerMap
