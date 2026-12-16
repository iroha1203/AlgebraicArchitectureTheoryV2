import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeMaps

/-! # Coefficient change on polynomial declaration data in Definition 10.4

## Implementation notes

The coefficient pullback of a polynomial model does not strictly
commute with restriction of its declaration names. Use the inverse
exchange at each endpoint of the transition and only then read
the maps on the common sorts.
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

/-- A declaration transition at a common sort of the two original models. -/
def edge (A : (wholeContext r b S).Raw K) (i j : K.Index) (s : P.signature.SortType)
    (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    (A.obj j).str.carrier ⟨s,hj⟩ ⟶ (A.obj i).str.carrier ⟨s,hi⟩ :=
  (A.iso.hom (i,j)).onSort ⟨s,hi,hj⟩

variable (f : T ⟶ S)

/-- Pull back each polynomial chart without changing its prescribed ranks. -/
def baseCharts : (wholeContext r b S).Charts K ⥤ (wholeContext r b T).Charts K :=
  Functor.pi fun _ => sheafPolynomialModelPullback f

/-- Pull back each polynomial model on a common declaration context. -/
def basePairs : (wholeContext r b S).Overlaps K ⥤ (wholeContext r b T).Overlaps K :=
  Functor.pi fun _ => sheafPolynomialModelPullback f

/-- Exchange with both declaration restrictions in (10.1). -/
def baseChange : Transition.Change
    ((wholeContext r b S).source K) ((wholeContext r b S).target K)
    ((wholeContext r b T).source K) ((wholeContext r b T).target K)
    (baseCharts r b K f) (basePairs r b K f) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Whole r b S (K.piece i)) z.2)
      (exchange f r b ((Inclusion.Native.meets P).right (K.piece z.1) (K.piece z.2))).symm,
    NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Whole r b S (K.piece i)) z.1)
      (exchange f r b ((Inclusion.Native.meets P).left (K.piece z.1) (K.piece z.2))).symm⟩

/-- Every map in Definition 10.4 keeps its original linear action after pullback. -/
theorem baseChange_map_onSort {A B : (wholeContext r b S).Raw K} (m : A ⟶ B)
    (i : K.Index) (s : SortName (K.piece i)) :
    (((baseChange r b K f).apply.map m).app i).onSort s =
      (Scheme.Modules.pullback f).map ((m.app i).onSort s) := rfl

end SHIGURE.PolySupport
