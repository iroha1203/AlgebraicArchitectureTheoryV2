import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBase

/-! # Reading a changed polynomial transition in Definition 10.4

## Implementation notes

Read the three factors of the changed transition on a common bundle.
The two exchanges then disappear by their component formulas. Simply
omitting the two factors on polynomial models would give mismatched
source and target objects.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl PolyBridge
universe u v w t a b' c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- On each common sort the declaration transition is just the pullback
of the previous one, for any coefficient change in the polynomial case. -/
theorem edge_baseChange (f : T ⟶ S) (A : (wholeContext r b S).Raw K) (i j : K.Index)
    (s : P.signature.SortType) (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    edge r b K ((baseChange r b K f).move A) i j s hi hj =
      (Scheme.Modules.pullback f).map (edge r b K A i j s hi hj) := by
  let t : SortName (WholeContext.Presentation.intersection K (i,j)) := ⟨s,hi,hj⟩
  let l := (Inclusion.Native.meets P).left (K.piece i) (K.piece j)
  let m := (Inclusion.Native.meets P).right (K.piece i) (K.piece j)
  change (exchangeAt f m (A.obj j)).inv.onSort t ≫
      (Scheme.Modules.pullback f).map ((A.iso.hom (i,j)).onSort t) ≫
      (exchangeAt f l (A.obj i)).hom.onSort t = _
  erw [exchangeAt_inv, exchangeAt_hom, Category.id_comp, Category.comp_id]
  rfl

/-- The transition recovered from a global model in Theorem 10.6 is the
identity on each original bundle, regardless of the chosen comparison lift. -/
theorem edge_compare (A : Whole r b S U) (i j : K.Index)
    (s : P.signature.SortType) (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    edge r b K (((wholeContext r b S).compare K).obj A).obj i j s hi hj =
      𝟙 (A.str.carrier ⟨s,K.subset i hi⟩) :=
  eq_of_heq (compare_edge r b K A i j ⟨s,hi,hj⟩)

end SHIGURE.PolySupport
