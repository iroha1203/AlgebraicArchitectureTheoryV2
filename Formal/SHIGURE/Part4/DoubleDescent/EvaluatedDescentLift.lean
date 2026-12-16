import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentData

/-! # Recovering evaluated records with prescribed identifications in Theorem 10.8

## Implementation notes

The two local identifications determine the components of the isomorphism
in the categorical pullback. Keeping them in a `Lift` allows the comparison
of Theorem 10.6 to preserve both choices. An essential surjectivity proof
alone would hide those components.
-/

noncomputable section
namespace SHIGURE.EvaluatedDescent
open CategoryTheory CategoryTheory.Limits ConstrainedChanges Reconstruction
universe u v w t i j k l m n p q
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {V : Type m} [Category.{n} V] {W : Type p} [Category.{q} W]
  {F : C ⥤ M} {G : D ⥤ N} {I : V ⥤ M} {J : W ⥤ N}
  {R : C ⥤ D} {S : M ⥤ N} {T : V ⥤ W}
  (e : R ⋙ G ≅ F ⋙ S) (d : T ⋙ J ≅ I ⋙ S)

/-- Object descent in Theorem 10.8. Full faithfulness on evaluation records
recovers the comparison. The projections of the local isomorphism reduce
to the given identifications on the marked record and the allowed value. -/
@[simps! obj localIso_hom_fst localIso_hom_snd localIso_inv_fst localIso_inv_snd]
def recover [S.Full] [S.Faithful] (X : CategoricalPullback G J)
    (L : Lift R X.fst) (H : Lift T X.snd) : Lift (restrict e d) X where
  obj := assemble e d X L H
  localIso := CategoricalPullback.mkIso
    (x := (restrict e d).obj (assemble e d X L H)) (y := X) L.localIso H.localIso (by
      change G.map L.localIso.hom ≫ X.iso.hom =
        (e.hom.app L.obj ≫ S.map (assemble e d X L H).iso.hom ≫ d.inv.app H.obj) ≫
          J.map H.localIso.hom
      rw [assemble_formula, transported_hom]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.map_inv_hom_id,
        Category.comp_id])

end SHIGURE.EvaluatedDescent
