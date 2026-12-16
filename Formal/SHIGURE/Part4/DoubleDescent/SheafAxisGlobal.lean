import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisEdge
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextEdges

/-! # Global sheaves on the declaration overlaps of Theorem 10.6

## Implementation notes

The two field presentations of an overlap can have different carriers.
Following either inverse endpoint comparison by the local marking gives
the same global marking. This identifies the original transition without
requiring strict composition of the field comparisons.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U) (A : Whole S U)

/-- On any subcontext of a chart, the inverse endpoint in Theorem 10.6
recovers the marking of the global carrier. -/
private theorem endpoint_inv_marking (i : K.Index) (h : V ≤ K.piece i) (s : SortName V) :
    ((presentation S P).endpoint K A i h).inv.app s.val s.property ≫
      (marking (restrictDeclarations (inclusion h)
        (restrictDeclarations (inclusion (K.subset i)) A)) s).hom =
      (marking A (includeSort (K.subset i) (includeSort h s))).hom := by
  let B := restrictDeclarations (inclusion (K.subset i)) A
  let r := includeSort h s
  change (((inverseRestrictionIso S (K.subset i)).inv.app A).app r.val r.property ≫
    ((inverseRestrictionIso S h).inv.app B).app s.val s.property) ≫
      (marking (restrictDeclarations (inclusion h) B) s).hom = _
  rw [Category.assoc, marking_inv h B s, marking_inv (K.subset i) A r]

/-- Cancellation for the two paths in the marking square of a global edge. -/
private theorem cancel_markings {C : Type v} [Category.{w} C] {X Y Z T : C}
    (m : X ≅ T) (n : Y ≅ T) (p : X ≅ Z) (q : Y ≅ Z) (f : T ⟶ T)
    (h : (p.hom ≫ q.inv) ≫ n.hom = m.hom ≫ f)
    (e : p.inv ≫ m.hom = q.inv ≫ n.hom) : f = 𝟙 _ := by
  apply (cancel_epi m.hom).mp
  rw [← h, Category.comp_id, Category.assoc, ← e, Iso.hom_inv_id_assoc]

/-- For a global sheaf realization in Theorem 10.6, the comparison induces
the identity on every sort shared by two declaration charts. -/
theorem edge_compare (i j : K.Index) (s : P.signature.SortType)
    (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    edge K (((presentation S P).compare K).obj A).obj i j s hi hj = 𝟙 _ := by
  let h := (Inclusion.Native.meets P).right (K.piece i) (K.piece j)
  let g := (Inclusion.Native.meets P).left (K.piece i) (K.piece j)
  let W := WholeContext.Presentation.intersection K (i,j)
  let r : SortName W := ⟨s,hi,hj⟩
  let F := DeclFields.atSort (R := SheafDecl.rules S P) (U := W) r.val r.property
  let X := restrictDeclarations (inclusion h) (restrictDeclarations (inclusion (K.subset j)) A)
  let Y := restrictDeclarations (inclusion g) (restrictDeclarations (inclusion (K.subset i)) A)
  let f : X ⟶ Y := (((presentation S P).compare K).obj A).obj.iso.hom (i,j)
  refine cancel_markings (marking X r) (marking Y r)
    (F.mapIso ((presentation S P).endpoint K A j h))
    (F.mapIso ((presentation S P).endpoint K A i g)) (f.onSort r) ?_ ?_
  · have e := congrArg F.map ((presentation S P).compare_edge K A i j)
    exact (congrArg (· ≫ (marking Y r).hom) e.symm).trans (marking_naturality f r)
  · exact (endpoint_inv_marking K A j h r).trans (endpoint_inv_marking K A i g r).symm

end SHIGURE.SheafSupport
