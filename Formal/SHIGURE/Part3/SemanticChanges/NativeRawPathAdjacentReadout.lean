import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveWitnessTransport

/-! # Read a witnessed adjacent arrow through the two native endpoint comparisons -/

universe u v w z a b e eh f fh

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {C' : Type a} [Category.{b} C'] {D' : Type*} [Category D']
  {E : Type e} [Groupoid.{eh} E] {E' : Type f} [Groupoid.{fh} E']
  (source : E ⥤ ChangeGroupoid C) (target : E' ⥤ ChangeGroupoid D)
  (L : C ⥤ D) (edges : E ⥤ E') (readEdges : edges ⋙ target ≅ source ⋙ mapChanges L)

/-- Reading the whole adjacent arrow includes the source and target glue and the two actual endpoint isomorphisms. -/
theorem generalPathMap_adjacent_readout {F : C ⥤ C'} {G : D ⥤ D'} {K : C' ⥤ D'}
    (read : F ⋙ K ≅ L ⋙ G) {n : ℕ} (X : GeneralChangePath source n) (i : Fin n) :
    read.hom.app (X.vertex i.castSucc).of ≫
      G.map (((generalPathMap source target L edges readEdges n).obj X).adjacent i) ≫
        read.inv.app (X.vertex i.succ).of =
      K.map (F.map (X.adjacent i)) := by
  rw [generalPathMap_adjacent]
  have natural := read.hom.naturality (X.adjacent i)
  change K.map (F.map (X.adjacent i)) ≫ read.hom.app (X.vertex i.succ).of =
    read.hom.app (X.vertex i.castSucc).of ≫ G.map (L.map (X.adjacent i)) at natural
  rw [← Category.assoc, ← natural, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

end SHIGURE.SemanticChanges
