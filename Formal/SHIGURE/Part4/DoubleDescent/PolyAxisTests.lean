import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBase
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextTests

/-! # Testing the polynomial declaration cocycle in Theorem 10.6

## Implementation notes

Restriction of a total polynomial model at the ranks and degrees of
Proposition 7.9 preserves its retained modules definitionally. Evaluate
the equality of the field functors at one sort before removing transport.
The two endpoint comparisons then act by identities on the original
modules. Faithfulness of the inclusion of bundles reflects both tests.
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

/-- At a retained sort of a total polynomial model, the target comparison
in Definition 10.4 fixes the original module. -/
private theorem square_hom (h : V ≤ U) (X : Whole r b S U) (s : SortName V) :
    ((((wholeContext r b S).square h).hom.app X).app s.val s.property).hom =
      𝟙 (X.str.carrier (SheafBridge.includeSort h s)) := by
  let π : LocalData r b S V ⥤ S.Modules :=
    atSort (R := rules S P r b) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsFiniteLocallyFreeModule)
  have e := WholeContext.Presentation.fixedMap π _ _
    (eqToHom_app (restriction_fields r b S h) X)
  exact eq_of_heq e

/-- The inverse comparison at the source of a polynomial transition in
Definition 10.4 fixes the same module whenever the sort is retained. -/
private theorem square_inv (h : V ≤ U) (X : Whole r b S U) (s : SortName V) :
    ((((wholeContext r b S).square h).inv.app X).app s.val s.property).hom =
      𝟙 (X.str.carrier (SheafBridge.includeSort h s)) := by
  let π : LocalData r b S V ⥤ S.Modules :=
    atSort (R := rules S P r b) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsFiniteLocallyFreeModule)
  have e := WholeContext.Presentation.fixedMap π _ _
    (eqToHom_app (restriction_fields r b S h).symm X)
  exact eq_of_heq e

/-- Reading a polynomial transition of Definition 10.4 at a sort common to
both charts gives its original linear map, even before the cocycle test. -/
theorem component_hom (A : (wholeContext r b S).Raw K) (i j : K.Index)
    (s : P.signature.SortType) (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    ((wholeContext r b S).component K A i j s hi hj).hom = edge r b K A i j s hi hj := by
  let h := (Inclusion.Native.meets P).right (K.piece i) (K.piece j)
  let g := (Inclusion.Native.meets P).left (K.piece i) (K.piece j)
  let t : SortName (WholeContext.Presentation.intersection K (i,j)) := ⟨s,hi,hj⟩
  change ((((wholeContext r b S).square h).inv.app (A.obj j)).app t.val t.property).hom ≫
      edge r b K A i j s hi hj ≫
      ((((wholeContext r b S).square g).hom.app (A.obj i)).app t.val t.property).hom = _
  erw [square_inv r b h (A.obj j) t, square_hom r b g (A.obj i) t,
    Category.id_comp, Category.comp_id]

/-- For the total polynomial fragment of Theorem 10.6 with fixed ranks and
degree bounds, the declaration equations of Definition 10.4 are equivalent
to the unit and cocycle equations on the original modules. -/
theorem valid_iff_edges (A : (wholeContext r b S).Raw K) :
    (wholeContext r b S).valid K A ↔
      (∀ i s hi, edge r b K A i i s hi hi = 𝟙 _) ∧
      ∀ i j k s hi hj hk, edge r b K A j k s hj hk ≫ edge r b K A i j s hi hj =
        edge r b K A i k s hi hk := by
  let π := ObjectProperty.ι (show ObjectProperty S.Modules from IsFiniteLocallyFreeModule)
  rw [WholeContext.Presentation.valid_iff]
  apply and_congr
  · refine forall_congr' fun i => forall_congr' fun s => forall_congr' fun hi => ?_
    rw [← π.map_injective_iff, π.map_id]
    simp only [π, ObjectProperty.ι_map, component_hom]
    rfl
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
      forall_congr' fun s => forall_congr' fun hi => forall_congr' fun hj => forall_congr' fun hk => ?_
    rw [← π.map_injective_iff, π.map_comp]
    simp only [π, ObjectProperty.ι_map, component_hom]

end SHIGURE.PolySupport
