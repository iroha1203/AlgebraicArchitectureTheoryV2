import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverEffective
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverFull

/-! # Theorem 10.3 on all primitive sheaf structures, including nonsplit carriers -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) {sig : Signature.{u}}

/-- The comparison of Theorem 10.3 is an equivalence on all preservation maps. -/
instance comparisonIsEquivalence (sig : Signature.{u}) : (comparison C sig).IsEquivalence where
  essSurj := ⟨fun D => ⟨D.glue D.coherent, ⟨effective D⟩⟩⟩

variable {C} {D E : Data C sig} (m : D ⟶ E)

/-- Recover an arbitrary descent arrow using the actual matching sheaves. -/
def globalMap : D.glue D.coherent ⟶ E.glue E.coherent :=
  (comparison C sig).preimage ((effective D).hom ≫ m ≫ (effective E).inv)

/-- The global arrow respects the chosen identifications of the glued objects. -/
theorem globalMap_square :
    (comparison C sig).map (globalMap m) ≫ (effective E).hom = (effective D).hom ≫ m := by
  unfold globalMap
  rw [CategoryTheory.Functor.map_preimage, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Restricting recovers every component using the Part II primitive isomorphisms. -/
theorem globalMap_app (i : C.I₀) :
    (restrictStructureFunctor sig (C.f i)).map (globalMap m) ≫ (E.restrictGlueIso E.coherent i).hom =
      (D.restrictGlueIso D.coherent i).hom ≫ m.app i :=
  congrArg (fun f => f.app i) (globalMap_square m)

/-- No invertibility condition is necessary for descent, and local inverses suffice. -/
theorem globalMap_isIso_iff : IsIso (globalMap m) ↔ ∀ i, IsIso (m.app i) := by
  refine Iff.trans ?_ (isIso_iff m)
  constructor
  · intro h
    exact IsIso.of_isIso_fac_left (globalMap_square m).symm
  · intro h
    haveI : IsIso ((comparison C sig).map (globalMap m)) :=
      IsIso.of_isIso_fac_right (globalMap_square m)
    exact isIso_of_reflects_iso _ (comparison C sig)

/-- Each local inverse is the restriction of the same global inverse. -/
theorem inverse_app (h : ∀ i, IsIso (m.app i)) (i : C.I₀) :
    letI := (globalMap_isIso_iff m).mpr h
    letI := h i
    (restrictStructureFunctor sig (C.f i)).map (inv (globalMap m)) ≫
      (D.restrictGlueIso D.coherent i).hom =
      (E.restrictGlueIso E.coherent i).hom ≫ inv (m.app i) := by
  letI := (globalMap_isIso_iff m).mpr h
  letI := h i
  have sq : CommSq ((restrictStructureFunctor sig (C.f i)).mapIso
      (asIso (globalMap m))).hom (D.restrictGlueIso D.coherent i).hom
      (E.restrictGlueIso E.coherent i).hom (asIso (m.app i)).hom := ⟨globalMap_app m i⟩
  exact sq.horiz_inv.w

end SHIGURE.SheafCover
