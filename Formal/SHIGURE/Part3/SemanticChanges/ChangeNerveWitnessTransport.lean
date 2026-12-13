import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsTransport

/-! # Natural reconstruction of paths with original rule witnesses -/

universe u v w z e eh f fh

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
variable {E : Type e} [Groupoid.{eh} E] {E' : Type f} [Groupoid.{fh} E']
variable (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid D)
variable (B : C ⥤ D) (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B)

/-- The reconstructed adjacent arrow transports the original edge and both endpoint identifications. -/
theorem generalPathMap_adjacent {n : ℕ} (x : GeneralChangePath F n) (i : Fin n) :
    ((generalPathMap F F' B L η n).obj x).adjacent i = B.map (x.adjacent i) := by
  let t := η.app (x.edge i)
  let a := t.hom.iso
  have invEq : t.inv.iso.hom = a.inv := by
    have cancel : a.hom ≫ t.inv.iso.hom = 𝟙 _ :=
      congrArg (fun f : (L ⋙ F').obj (x.edge i) ⟶ (L ⋙ F').obj (x.edge i) => f.iso.hom) t.hom_inv_id
    exact (cancel_epi a.hom).mp (cancel.trans a.hom_inv_id.symm)
  change (B.map (x.sourceIso i).hom ≫ t.inv.iso.hom.left) ≫
      (F'.obj (L.obj (x.edge i))).of.hom ≫ (a.hom.right ≫ B.map (x.targetIso i).hom) =
    B.map ((x.sourceIso i).hom ≫ (F.obj (x.edge i)).of.hom ≫ (x.targetIso i).hom)
  have square : a.hom.left ≫ B.map (F.obj (x.edge i)).of.hom =
      (F'.obj (L.obj (x.edge i))).of.hom ≫ a.hom.right := Arrow.w a.hom
  have cancel : a.inv.left ≫ (F'.obj (L.obj (x.edge i))).of.hom ≫ a.hom.right =
      B.map (F.obj (x.edge i)).of.hom := by
    rw [← square, ← Category.assoc, Arrow.inv_hom_id_left a, Category.id_comp]
  rw [invEq]
  simp only [Category.assoc, B.map_comp, reassoc_of% cancel]

/-- For Theorem 7.7, recover each in-range successor arrow from the witnessed path to check
naturality of reconstruction. -/
private theorem pathAdjacent {n : ℕ} (x : GeneralChangePath F n) (k : ℕ) (hk : k < n) :
    ((generalPathToChangeNerve C F n).obj x).of.map' k (k + 1) = x.adjacent ⟨k, hk⟩ :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ (fun i => (x.vertex i).of) x.adjacent k hk

/-- Reconstruction of both full witnessed diagrams is natural under the
actual semantic functor, with identity comparison at every vertex. -/
def generalPathToChangeNerveNaturality (n : ℕ) :
    generalPathMap F F' B L η n ⋙ generalPathToChangeNerve D F' n ≅
      generalPathToChangeNerve C F n ⋙ changeNerveMap B n :=
  NatIso.ofComponents (fun x => Core.isoMk
    (ComposableArrows.isoMk (fun _ => Iso.refl _) (by
      intro k hk
      let y := (generalPathMap F F' B L η n).obj x
      change ((generalPathToChangeNerve D F' n).obj y).of.map' k (k + 1) ≫ 𝟙 _ =
        𝟙 _ ≫ B.map (((generalPathToChangeNerve C F n).obj x).of.map' k (k + 1))
      rw [Category.comp_id, Category.id_comp, pathAdjacent F', pathAdjacent F]
      exact generalPathMap_adjacent F F' B L η x ⟨k, hk⟩))) (by
    intro x y a
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change B.map (a.vertex i).iso.hom ≫ 𝟙 _ = 𝟙 _ ≫ B.map (a.vertex i).iso.hom
    simp only [Category.comp_id, Category.id_comp])

end SHIGURE.SemanticChanges
