import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEffective

/-!
# Carrier coordinates of the native descent isomorphism in Section 10.1

## Implementation notes

The copied charts use the original carriers. Evaluating the local
isomorphisms on these carriers removes the casts introduced by the
singleton extensions in successive Chapter 3 reducts.
-/

noncomputable section
namespace SHIGURE.CopyGlue
open CategoryTheory DeclarationContext Inclusion.Native

universe u
variable {P : PrimitivePresentation.{u}} {U W : DeclarationContext P}
  (K : DeclarationCover U) (F : Inclusion.Data (modelPresheaf P) K.piece)

/-- Read the local isomorphism of Theorem 10.3 on a sort retained by its patch. -/
def arrow (i : K.Index) (s : P.signature.SortType)
    (hs : Declaration.sort s ∈ (K.piece i).declarations)
    (z : (global K F).obj.carrier s) : (pieceModel K F i).obj.carrier s :=
  Models.onSort (localIso K F i).hom s hs
    (cast ((global K F).obj.restrict_carrier (K.subset i) hs).symm z)

/-- The overlap square of Theorem 10.3 identifies the two values of `arrow`
on any sort retained by the common subcontext. -/
theorem component_arrow {i j : K.Index} (a : W ≤ K.piece i) (b : W ≤ K.piece j)
    (s : P.signature.SortType) (hs : Declaration.sort s ∈ W.declarations)
    (z : (global K F).obj.carrier s) :
    component (A := pieceModel K F j) (B := pieceModel K F i) (a := b) (b := a)
      (F.iso i j a b).hom s hs (arrow K F j s (b hs) z) = arrow K F i s (a hs) z := by
  have h := local_square K F i j a b
  change eqToHom (((global K F).restrict_comp (K.subset j) b).trans
    ((global K F).restrict_comp (K.subset i) a).symm) ≫
      (DeclarationContext.res a).map (localIso K F i).hom = _ at h
  have e := congrArg (fun f =>
    component (A := (global K F).restrict (K.subset j)) (B := pieceModel K F i)
      (a := b) (b := a) f s hs
      (cast ((global K F).obj.restrict_carrier (K.subset j) (b hs)).symm z)) h.symm
  simp only [component_apply, Models.comp_onSort, Models.eqToHom_onSort, res_onSort,
    selectedMap_apply, cast_cast, cast_eq] at e
  exact e

end SHIGURE.CopyGlue
