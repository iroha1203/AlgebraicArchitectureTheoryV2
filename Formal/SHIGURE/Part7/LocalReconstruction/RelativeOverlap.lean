import Formal.SHIGURE.Part7.LocalReconstruction.RelativeGluing

/-! # Restoring the specified identification on a locally read overlap

## Implementation notes

Read each leg after assembling its source. Then the two round-trip
comparisons in the general formula cancel with their own inverses.
The identification of the assembled pair consequently reads to the
supplied local identification itself.
-/

noncomputable section

universe u v u' v' w z w' z' r s r' s'

namespace SHIGURE.Reconstruction.Relative.Gluing

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {M : Type w} [Category.{z} M] {M' : Type w'} [Category.{z'} M']
  {D : Type r} [Category.{s} D] {D' : Type r'} [Category.{s'} D']
  (L : C ≌ C') (B : M ⥤ M') [B.Full] [B.Faithful] (R : D ≌ D')
  (F : C ⥤ M) (G : D ⥤ M)

local notation "P" => CategoricalPullback (L.inverse ⋙ F ⋙ B) (R.inverse ⋙ G ⋙ B)

/-- The original pullback and its table presentation using both assembled legs. -/
def paired : CategoricalPullback F G ≌ P :=
  equivalence L B R (L.funInvIdAssoc (F ⋙ B)) (R.funInvIdAssoc (G ⋙ B))

/-- Assembly of the overlap restores the supplied isomorphism, with both directions. -/
theorem paired_identification (x : P) :
    B.mapIso ((paired L B R F G).inverse.obj x).iso = x.iso := by
  let E := paired L B R F G
  let y := E.inverse.obj x
  have h := (E.counitIso.hom.app x).w
  change (F ⋙ B).map (L.inverse.map (L.counit.app x.fst)) ≫ x.iso.hom =
    ((L.funInvIdAssoc (F ⋙ B)).hom.app (L.inverse.obj x.fst) ≫
      B.map y.iso.hom ≫ (R.funInvIdAssoc (G ⋙ B)).inv.app (R.inverse.obj x.snd)) ≫
    (G ⋙ B).map (R.inverse.map (R.counit.app x.snd)) at h
  rw [L.funInvIdAssoc_hom_app, R.funInvIdAssoc_inv_app, L.unitInv_app_inverse,
    Category.assoc, Category.assoc, ← (G ⋙ B).map_comp, R.unit_inverse_comp,
    (G ⋙ B).map_id (R.inverse.obj x.snd)] at h
  have k := (cancel_epi ((F ⋙ B).map (L.inverse.map (L.counit.app x.fst)))).mp h
  exact Iso.ext (k.trans (Category.comp_id _)).symm

/-- There is only one isomorphism on the assembled records reading to this graph. -/
theorem paired_unique (x : P) (i : F.obj (L.inverse.obj x.fst) ≅ G.obj (R.inverse.obj x.snd)) :
    B.mapIso i = x.iso ↔ i = ((paired L B R F G).inverse.obj x).iso := by
  rw [← paired_identification L B R F G x]
  exact B.mapIso_injective.eq_iff

end SHIGURE.Reconstruction.Relative.Gluing
