import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeSquare

/-! # Descent of model isomorphisms in Proposition 12.18

## Implementation notes

A family in the cores gives an isomorphism in the full descent
category by the overlap squares. Full faithfulness then lifts the
isomorphism itself, so one need not choose separate lifts of the two
inverse maps and verify their composites again.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))
  {x y : Core (Models U)} (b : View.Pieces (diagram c p) x y)
  (h : View.Match (D := diagram c p) (x := x) (y := y) b)
open Inclusion.Native

/-- A compatible family gives an isomorphism of the complete
descent data, including all smaller declaration contexts. -/
def patchesIso : (comparison c).obj x.of ≅ (comparison c).obj y.of :=
  Inclusion.Data.isoMk (fun i => (b i).iso)
    (Inclusion.Data.ofSquares (A := (comparison c).obj x.of) (B := (comparison c).obj y.of)
      (meets P) (fun i => (b i).iso.hom) (matched c p b h)).comm

/-- The preimage is an actual isomorphism by full faithfulness in Theorem 10.3. -/
def descend : x ⟶ y :=
  .mk ((comparison c).preimageIso (patchesIso c p b h))

include h in
/-- Restriction recovers the original arrows on every patch. -/
theorem recover (i : c.Index) :
    (view c p).read (x := x) (y := y) (piece (patches c) i) (descend c p b h) = b i := by
  apply Core.hom_ext
  exact congrArg (fun f => f.app i)
    ((comparison c).map_preimage (patchesIso c p b h).hom)

/-- Every compatible family descends uniquely, without extra
hypotheses on the order or cardinality of the cover. -/
theorem descent : (view c p).Descent := by
  intro X Y a ha
  refine ⟨descend c p a ha, recover c p a ha, ?_⟩
  intro f hf
  apply Core.hom_ext
  apply c.maps_eq_of_restrict_eq
  intro i
  exact congrArg (fun e => e.iso.hom) ((hf i).trans (recover c p a ha i).symm)

end Native

end SHIGURE.Banded.Loop
