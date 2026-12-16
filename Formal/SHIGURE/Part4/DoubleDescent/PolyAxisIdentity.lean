import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBase

/-! # Faithfulness of the identity coefficient change in Definition 10.4 -/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl PolyBridge
universe u v w t a b' c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- The Chapter 7 pullback along the identity detects equality on each chart. -/
private theorem id_injective {X Y : Whole r b S V} {g h : X ⟶ Y}
    (e : g.pullback (𝟙 S) = h.pullback (𝟙 S)) : g = h := by
  apply (cancel_epi X.pullbackIdIso.hom).mp
  exact g.pullbackId_naturality.symm.trans ((congrArg (fun t => t ≫ Y.pullbackIdIso.hom) e).trans
    h.pullbackId_naturality)

/-- Even without the two declaration tests of Definition 10.4, the original
linear maps are determined after the identity change of coefficients. -/
theorem id_faithful (S : Scheme.{u}) : (baseChange r b K (𝟙 S)).apply.Faithful where
  map_injective := by
    intro A B g h e
    apply Transition.hom_ext
    funext i
    exact id_injective r b (V := K.piece i) (S := S) (X := A.obj i) (Y := B.obj i)
      (g := g.app i) (h := h.app i) (congrArg (fun m => m.app i) e)

end SHIGURE.PolySupport
