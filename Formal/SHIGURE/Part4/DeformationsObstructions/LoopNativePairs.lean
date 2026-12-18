import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeEdge

/-! # The descent data of a coherent family in Proposition 12.18

## Implementation notes

Use the canonical pair and triple intersections before extending the
data by pull. Common subcontexts in Definition 10.2 need not belong to
the intersection diagram. The extension supplies those additional
components with their comparison transports.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))
  [LinearOrder c.Index] (g : Transitions (diagram c p))

/-- The triple equation on the literal intersection is the cocycle
of Definition 10.2, with the same order of composition. -/
def pairs (h : g.Coherent) :
    Inclusion.Pairs (modelPresheaf P) (Inclusion.Native.meets P) c.piece where
  obj := p
  iso := edge c p g
  unit i := congrArg (fun f => f.iso.hom) (g.entry_self (left c i i))
  cocycle i j k := by
    let R := meet c (double c i j) (piece (patches c) k)
    have hi : R ≤ piece (patches c) i := fun _ hx => hx.1.1
    have hj : R ≤ piece (patches c) j := fun _ hx => hx.1.2
    have hk : R ≤ piece (patches c) k := fun _ hx => hx.2
    exact (congrArg₂ (fun a b => a ≫ b) (edge_pull c p g hj hk)
      (edge_pull c p g hi hj)).trans
        ((congrArg (fun f => f.iso.hom) (h.entry_comp hi hj hk)).trans
          (edge_pull c p g hi hk).symm)

/-- Extend the transitions to arbitrary common declaration subcontexts. -/
abbrev datum (h : g.Coherent) := (pairs c p g h).extend

/-- Evaluation on the intersection diagram returns the specified transitions. -/
theorem datum_entry (h : g.Coherent) {A : Region (patches c)} {i j : c.Index}
    (hi : A ≤ piece (patches c) i) (hj : A ≤ piece (patches c) j) :
    ((datum c p g h).iso i j (smaller c hi) (smaller c hj)).hom =
      (g.entry hi hj).iso.hom := edge_pull c p g hi hj

end Native

end SHIGURE.Banded.Loop
