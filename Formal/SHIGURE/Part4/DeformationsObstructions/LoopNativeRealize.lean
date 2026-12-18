import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeIdentify
import Formal.SHIGURE.Part4.DeformationsObstructions.BandOnPair

/-! # Recovery of every prescribed transition in Proposition 12.18 -/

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

/-- The square of Theorem 10.3 expressed on the single restriction
of the global model to a common region. -/
theorem square {A : Region (patches c)} {i j : c.Index}
    (hi : A ≤ piece (patches c) i) (hj : A ≤ piece (patches c) j) :
    (alignment c p g h).read hj ≫ g.entry hi hj = (alignment c p g h).read hi := by
  apply Core.hom_ext
  have e := local_square c (datum c p g h) i j (smaller c hi) (smaller c hj)
  change eqToHom (((global c (datum c p g h)).restrict_comp (c.subset j) (smaller c hj)).trans
    ((global c (datum c p g h)).restrict_comp (c.subset i) (smaller c hi)).symm) ≫ _ = _ at e
  rw [coreCategory_comp_iso, Iso.trans_hom,alignment_read,alignment_read,Category.assoc,
    ← datum_entry c p g h hi hj,← e,eqToHom_trans_assoc]

/-- The local identifications recover exactly the original family. -/
theorem restored : (alignment c p g h).induced = g := by
  funext s
  rw [Identification.induced_apply, ← square c p g h (overlap_le _ s 0) (overlap_le _ s 1),
    IsIso.inv_hom_id_assoc,g.entry_pair]

/-- The object part of effective descent follows from Theorem 10.3. -/
theorem effective : Effective (diagram c p) :=
  fun f hf => ⟨assembled c p f hf, alignment c p f hf, restored c p f hf⟩

end Native

end SHIGURE.Banded.Loop
