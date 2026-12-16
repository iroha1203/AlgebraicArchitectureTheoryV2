import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEquiv
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectView
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentCarrier

/-!
# Strict agreement after choosing the native carriers in Theorem 10.3

The specified overlap isomorphisms act by equality after transport.
Both the model equalities and the original transition maps will be
used to recover an isomorphism in the descent category.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  (A : Data (modelPresheaf P) cover.piece)

/-- Local interpretation in the coordinates of the chosen carriers. -/
abbrev aligned (i : cover.Index) : Models (cover.piece i) :=
  transported (pieceModel cover A i) (carrier cover A)
    (fun s hs => (identify cover A s hs).symm)

/-- The comparison to the given local realization. -/
def chart (i : cover.Index) : aligned cover A i ≅ pieceModel cover A i :=
  transportIso _ _ _

variable {W : DeclarationContext P} {i j : cover.Index} (a : W ≤ cover.piece i)
  (b : W ≤ cover.piece j)

/-- Transport the original identification to the chosen local coordinates. -/
def across : (aligned cover A j).restrict b ≅ (aligned cover A i).restrict a :=
  (DeclarationContext.res b).mapIso (chart cover A j) ≪≫ A.iso i j a b ≪≫
    ((DeclarationContext.res a).mapIso (chart cover A i)).symm

/-- Forward map of the comparison in the aligned coordinates. -/
theorem across_hom :
    (across cover A a b).hom =
      (DeclarationContext.res b).map (chart cover A j).hom ≫ (A.iso i j a b).hom ≫
        (DeclarationContext.res a).map (chart cover A i).inv := rfl

/-- Reading a retained point first forgets selection and then changes coordinates. -/
theorem readCarrier_apply (M : Models U) (X : P.signature.SortType → Type u)
    (e : ∀ s, Declaration.sort s ∈ U.declarations → X s ≃ M.obj.carrier s)
    (s : P.signature.SortType) (hs : Declaration.sort s ∈ U.declarations)
    (x : selectedCarrier U X s) :
    readCarrier M X e s hs x = e s hs (selectedMap U X s hs x) := rfl

/-- Evaluate an overlap component before and after the restriction casts. -/
theorem component_apply {V : DeclarationContext P} {M : Models U} {N : Models V}
    {c : W ≤ U} {d : W ≤ V} (f : M.restrict c ⟶ N.restrict d)
    (s : P.signature.SortType) (hs : Declaration.sort s ∈ W.declarations)
    (x : M.obj.carrier s) :
    component f s hs x = cast (N.obj.restrict_carrier d hs) (Models.onSort f s hs
      (cast (M.obj.restrict_carrier c hs).symm x)) := rfl

/-- After transport both sides retain precisely the same carrier. -/
theorem same_sort (s : P.signature.SortType) (hs : Declaration.sort s ∈ W.declarations) :
    ((aligned cover A j).restrict b).obj.carrier s = ((aligned cover A i).restrict a).obj.carrier s :=
  ((aligned cover A j).obj.restrict_carrier b hs).trans
    ((selectedCarrier_kept (carrier cover A) (b hs)).trans
      ((selectedCarrier_kept (carrier cover A) (a hs)).symm.trans
        ((aligned cover A i).obj.restrict_carrier a hs).symm))

/-- The transported overlap map is the identity on the shared coordinates. -/
theorem across_sort (s : P.signature.SortType) (hs : Declaration.sort s ∈ W.declarations)
    (x : ((aligned cover A j).restrict b).obj.carrier s) :
    Models.onSort (across cover A a b).hom s hs x = cast (same_sort cover A a b s hs) x := by
  have h := transition_eq cover A s a b hs
  simp only [across_hom, chart, Models.comp_onSort, res_onSort, transportIso_hom_onSort,
    transportIso_inv_onSort, readCarrier_apply, selectedMap_apply, cast_cast]
  simp only [component_apply] at h
  rw [← h, ← identify_symm]
  simp

end SHIGURE.Inclusion.Native
