import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionPolynomial
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionJoint

/-! # The original polynomial bundles detect the maps of Definition 10.4 -/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolySupport CoeffPairs.Nerve
universe t u v a b w
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- The restriction of polynomial models in Theorem 10.6 to each named piece. -/
abbrev pieces (i : K.Index) := diagramCut r b (K.subset i)

/-- At every coefficient scheme, two polynomial maps agreeing on all
declaration pieces agree at every sort of the given model. -/
theorem pieces_faithful (Y : Scheme.{u}) :
    (Functor.pi' fun i => (pieces r b K i).cut Y).Faithful where
  map_injective := by
    intro A B g h e
    apply SheafPolynomialHom.ext
    funext s
    obtain ⟨i, hi⟩ := K.covers s.property
    let t : DeclarationContext.Selected.SortName (K.piece i) := ⟨s.val, hi⟩
    have q := congrArg (fun m => (m i).onSort t) e
    change ((restriction r b Y (K.subset i)).map g).onSort t =
      ((restriction r b Y (K.subset i)).map h).onSort t at q
    rw [restriction_map, restriction_map] at q
    exact q

end SHIGURE.PolyBridge
