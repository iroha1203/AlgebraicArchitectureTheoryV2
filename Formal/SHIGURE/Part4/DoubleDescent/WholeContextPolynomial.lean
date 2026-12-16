import Formal.SHIGURE.Part4.DoubleDescent.WholeContextEdges
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportRestriction

/-! # Declaration descent on the polynomial models of Theorem 10.6

## Implementation notes

Use the reduct at the original ranks and degrees of Proposition 7.9.
An arbitrary inverse to the field comparison could change the bundles
on the charts. Keeping the reduct makes both paths on each common sort
land in the same bundle without choosing a basis.
Use heterogeneous equality to record identity between the two
indexed carriers without reducing the entire descent comparison.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl PolyBridge

universe u
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)

/-- Declaration restrictions for the total polynomial fragment of Setting 10.1. -/
def wholeContext (S : Scheme.{u}) : WholeContext.Presentation (rules S P r b) where
  model V := Cat.of (Whole r b S V)
  cut h := restriction r b S h
  read V := fields r b S V
  equiv V := fields_isEquivalence r b S V
  square h := eqToIso (restriction_fields r b S h)

/-- The declaration step of Theorem 10.6 on bounded polynomial coefficient models. -/
theorem compare_equiv (S : Scheme.{u}) (K : DeclarationCover U) :
    ((wholeContext r b S).compare K).IsEquivalence :=
  (wholeContext r b S).compare_equiv K (PolyDecl.transport S P r b)

variable (K : DeclarationCover U)

/-- Each chart of the comparison retains the given linear map even for noninvertible arrows. -/
theorem compare_map {A B : Whole r b S U} (f : A ⟶ B) (i : K.Index)
    (s : SortName (K.piece i)) :
    ((((wholeContext r b S).compare K).map f).hom.app i).onSort s =
      f.onSort (SheafBridge.includeSort (K.subset i) s) :=
  restriction_map r b (K.subset i) f s

/-- A transition read as equality in the field presentation fixes each original carrier. -/
private theorem fixedSort {V : DeclarationContext P} {A B : Whole r b S V} (f : A ⟶ B)
    (s : SortName V) (e : ∃ p, (fields r b S V).map f = eqToHom p) :
    HEq (f.onSort s) (𝟙 (A.str.carrier s)) := by
  let π : LocalData r b S V ⥤ S.Modules :=
    atSort (R := rules S P r b) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsFiniteLocallyFreeModule)
  obtain ⟨p, h⟩ := e
  exact WholeContext.Presentation.fixedMap π p _ h

/-- The overlap of a global polynomial model fixes each original bundle on the intersection. -/
theorem compare_edge (A : Whole r b S U) (i j : K.Index)
    (s : SortName (WholeContext.Presentation.intersection K (i, j))) :
    let D := wholeContext r b S
    let Z := ((D.compare K).obj A).obj
    HEq ((Z.iso.hom (i, j)).onSort s)
      (𝟙 (((D.source K).obj Z.obj (i,j)).str.carrier s)) := by
  have eq := (wholeContext r b S).compare_edge_eqToHom K A i j
    (fun {V W} g => restriction_fields r b S g) (fun {V W} _ => rfl)
  let D := wholeContext r b S
  let Z := ((D.compare K).obj A).obj
  let u := (D.source K).obj Z.obj (i,j)
  let v := (D.target K).obj Z.obj (i,j)
  have test := fixedSort r b (V := WholeContext.Presentation.intersection K (i,j))
    (A := u) (B := v) (Z.iso.hom (i,j)) s eq
  exact test

end SHIGURE.PolySupport
