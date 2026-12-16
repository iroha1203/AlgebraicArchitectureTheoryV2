import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEffective
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectExample
import Formal.SHIGURE.Part4.DoubleDescent.InclusionRecovery

/-!
# Recovering a Boolean swap as a prescribed overlap in Theorem 10.3

Two copies of the primitive context use opposite coordinates. In
particular, retaining just the common type of carriers and replacing
the gluing map by identity would lose the specified identification.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native.Example
open CategoryTheory DeclarationContext Chapter3.OmittedLaw

/-- Two labelled copies of the Chapter 3 context. -/
def duplicate : DeclarationCover withoutLaw where
  Index := Bool
  piece _ := withoutLaw
  subset _ := Set.Subset.rfl
  covers h := ⟨false, h⟩

/-- The second coordinate system exchanges the Boolean values. -/
def coordinates (i : Bool) : ∀ s, Declaration.sort s ∈ withoutLaw.declarations →
    Bool ≃ (interpretation identities).obj.carrier s :=
  fun s hs => if i then exchange identities rfl s hs else
    (Equiv.swap true false).trans (exchange identities rfl s hs)

/-- Each of the two local models maps to the same reference model. -/
def label (i : Bool) :=
  transportIso (interpretation identities) (fun _ => Bool) (coordinates i)

/-- Local models and the specified changes of coordinates. -/
def swapped : Data (modelPresheaf presentation) duplicate.piece where
  obj i := transported (interpretation identities) (fun _ => Bool) (coordinates i)
  iso i j _ hi _ := (DeclarationContext.res hi).mapIso (label j ≪≫ (label i).symm)
  restrict i j _ _ hi hj g :=
    pull_map (F := modelPresheaf presentation)
      (X := withoutLaw) (label j ≪≫ (label i).symm).hom hj g
  unit i _ hi := by
    change (DeclarationContext.res hi).map ((label i).hom ≫ (label i).inv) = _
    rw [Iso.hom_inv_id, Functor.map_id]
    rfl
  cocycle i j l _ hi hj hl := by
    change (DeclarationContext.res hi).map ((label l).hom ≫ (label j).inv) ≫
      (DeclarationContext.res hi).map ((label j).hom ≫ (label i).inv) =
      (DeclarationContext.res hi).map ((label l).hom ≫ (label i).inv)
    rw [← Functor.map_comp]
    simp

/-- A Boolean value in the selected carrier of either patch. -/
def bit (i : Bool) (x : Bool) : (pieceModel duplicate swapped i).obj.carrier () :=
  cast (selectedCarrier_kept (fun _ => Bool) sort_covered).symm x

/-- The original overlap sends the Boolean value true to false. -/
theorem swap_transition :
    transition duplicate swapped () (i := true) (j := false) sort_covered sort_covered
      (bit false true) = bit true false := by
  rw [transition_eq duplicate swapped () (i := true) (j := false)
    (W := withoutLaw) (le_refl _) (le_refl _) sort_covered]
  change component (A := pieceModel duplicate swapped false) (B := pieceModel duplicate swapped true)
    (a := le_refl withoutLaw) (b := le_refl withoutLaw)
    ((DeclarationContext.res (le_refl withoutLaw)).map
      ((label false).hom ≫ (label true).inv)) () sort_covered (bit false true) = bit true false
  simp only [component, res_onSort, selectedMap_apply, cast_cast, cast_eq, Models.comp_onSort,
    label, transportIso_inv_onSort, transportIso_hom_onSort, readCarrier, bit]
  simp [coordinates]

/-- The identifications used to construct the global model recover
opposite labels and cannot identify the two occurrences of true. -/
theorem restored :
    Nonempty ((comparison duplicate).obj (global duplicate swapped) ≅ swapped) ∧
    identify duplicate swapped () (i := false) sort_covered (bit false true) =
      identify duplicate swapped () (i := true) sort_covered (bit true false) ∧
    identify duplicate swapped () (i := false) sort_covered (bit false true) ≠
      identify duplicate swapped () (i := true) sort_covered (bit true true) := by
  have h := identify_transition duplicate swapped () (i := true) (j := false)
    sort_covered sort_covered (bit false true)
  rw [swap_transition] at h
  refine ⟨⟨effective duplicate swapped⟩, h.symm, ?_⟩
  intro he
  have bad := (identify duplicate swapped () (i := true) sort_covered).injective (h.trans he)
  exact Bool.false_ne_true ((Equiv.cast (selectedCarrier_kept
    (fun _ => Bool) sort_covered).symm).injective bad)

end SHIGURE.Inclusion.Native.Example
