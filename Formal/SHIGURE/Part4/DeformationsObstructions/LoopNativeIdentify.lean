import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativePairs
import Formal.SHIGURE.Part4.DeformationsObstructions.BandEffective
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEffective

/-! # Local identifications supplied by Theorem 10.3 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))
  [LinearOrder c.Index] (g : Transitions (diagram c p))
  (h : g.Coherent)
open Inclusion.Native

/-- The native model glued from the prescribed coherent transitions. -/
def assembled : Core (Models U) := ⟨global c (datum c p g h)⟩

/-- Identification on the entire patch. The last transport accounts
for the restriction of the local model to its own domain. -/
def alignment : Identification (diagram c p) (assembled c p g h) := fun i =>
  .mk (localIso c (datum c p g h) i ≪≫ (eqToIso (Models.restrict_id (p i))).symm)

/-- Restricting a local identification to a subregion inserts just
the comparison of successive reducts of the global model. -/
theorem alignment_read {A : Region (patches c)} {i : c.Index}
    (hi : A ≤ piece (patches c) i) :
    ((alignment c p g h).read hi).iso.hom =
      eqToHom ((global c (datum c p g h)).restrict_comp (c.subset i) (smaller c hi)).symm ≫
        (res (smaller c hi)).map (localIso c (datum c p g h) i).hom := by
  change Inclusion.pull (modelPresheaf P) (h := c.subset i) (k := le_refl (c.piece i))
    (A := global c (datum c p g h)) (B := p i)
    ((localIso c (datum c p g h) i).hom ≫ eqToHom (Models.restrict_id (p i)).symm)
    (smaller c hi) = _
  rw [pull_eq,Functor.map_comp, eqToHom_map, Category.assoc,eqToHom_trans]
  simp only [eqToHom_refl, Category.comp_id]

end Native

end SHIGURE.Banded.Loop
