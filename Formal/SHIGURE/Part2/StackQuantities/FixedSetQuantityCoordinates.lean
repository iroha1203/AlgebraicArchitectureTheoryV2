import Formal.SHIGURE.Part2.StackQuantities.FixedSetProblem
import Mathlib.CategoryTheory.HomCongr

/-! # Original fixed-set quantities as scalar coordinates

A fixed Chapter 5 quantity has the free type on its original domain and
an empty relation family. Its actual related-type sheaf is therefore the
free module on that same domain. The free-sheaf universal property reads
its maps into the unit module as the original scalar coordinate family.
-/

noncomputable section
namespace SHIGURE.StackQuantities

open SHIGURE.Quantities AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent

universe u
variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}}
  {A : SHIGURE.Structure sig}

/-- The actual related type of a fixed-set quantity is free on its original domain. -/
def fixedSetQuantityTypeIso (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (j : L.Quantity) :
    originalQuantityTypeSheaf (fixedSetPrimitiveStructure L)
      ((fixedSetQuantityProblem L).quantities.type j) T hD ≅
        splitFreeModule T.base (L.Domain j) := by
  let D := (fixedSetPrimitiveStructure L).setCarrier T j
  change cokernel (0 : _ ⟶ freeFppfSetModule D (hD j)) ≅ _
  exact cokernelZeroIsoTarget ≪≫ freeFppfSetModuleSplitIso D (hD j) (Iso.refl _)

/-- Reading a fixed quantity into the unit module gives one scalar per original domain element. -/
def fixedSetQuantityHomEquiv (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (j : L.Quantity) :
    (originalQuantityTypeSheaf (fixedSetPrimitiveStructure L)
      ((fixedSetQuantityProblem L).quantities.type j) T hD ⟶ unitModule T.base) ≃
        (L.Domain j → (unitModule T.base).sections) :=
  (Iso.homCongr (fixedSetQuantityTypeIso L T hD j) (Iso.refl _)).trans
    (SheafOfModules.freeHomEquiv (unitModule T.base))

/-- All original fixed-set quantities are exactly their named scalar coordinates. -/
def fixedSetQuantityValuesEquiv (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit) :
    OriginalQuantitiesWithValues (fixedSetQuantityProblem L) T hD (unitModule T.base) ≃
      (L.Coordinate → (unitModule T.base).sections) where
  toFun q x := fixedSetQuantityHomEquiv L T hD x.1 (q x.1) x.2
  invFun q j := (fixedSetQuantityHomEquiv L T hD j).symm (fun x => q ⟨j, x⟩)
  left_inv q := by
    funext j
    exact (fixedSetQuantityHomEquiv L T hD j).symm_apply_apply (q j)
  right_inv q := by
    funext x
    exact congrFun ((fixedSetQuantityHomEquiv L T hD x.1).apply_symm_apply
      (fun y => q ⟨x.1, y⟩)) x.2

/-- The coordinate readout uses the original quantity and its original domain index. -/
theorem fixedSetQuantityValuesEquiv_apply (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues (fixedSetQuantityProblem L) T hD (unitModule T.base))
    (j : L.Quantity) (x : L.Domain j) :
    fixedSetQuantityValuesEquiv L T hD q ⟨j, x⟩ =
      fixedSetQuantityHomEquiv L T hD j (q j) x := rfl

/-- Compatible sections of a module sheaf are determined by their value on the whole scheme. -/
def moduleSectionsTopEquiv (X : Scheme.{u}) (M : X.Modules) :
    M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun s := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE le_top).op s)
    (fun {U V} f => by
      change M.val.map f (M.val.map (homOfLE le_top).op s) = _
      rw [← M.val.map_comp_apply]
      rfl)
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro U
    exact s.property (homOfLE le_top).op
  right_inv s := by
    exact congrFun ((M.val.presheaf ⋙ forget _).map_id (op ⊤)) s

/-- On the coefficient scheme the actual scalar sections recover the original coefficient ring. -/
def fixedSetScalarEquiv :
    (unitModule (Spec (CommRingCat.of k))).sections ≃ k :=
  (moduleSectionsTopEquiv _ _).trans
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv

/-- The fixed-set quantity maps recover exactly the Chapter 5 candidate functions. -/
def fixedSetOriginalCandidateEquiv (L : Presentation k A)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier
      (⟨Spec (CommRingCat.of k), fixedSetBasePoint⟩ : CoGrothendieck
        (StackGeometry.representedScheme (Spec (CommRingCat.of k))))) j |>.IsLocallySplit) :
    OriginalQuantitiesWithValues (fixedSetQuantityProblem L)
      (⟨Spec (CommRingCat.of k), fixedSetBasePoint⟩ : CoGrothendieck
        (StackGeometry.representedScheme (Spec (CommRingCat.of k)))) hD
      (unitModule (Spec (CommRingCat.of k))) ≃ L.Candidate k where
  toFun q j x := fixedSetScalarEquiv (fixedSetQuantityHomEquiv L _ hD j (q j) x)
  invFun q j := (fixedSetQuantityHomEquiv L _ hD j).symm
    (fun x => fixedSetScalarEquiv.symm (q j x))
  left_inv q := by
    funext j
    apply (fixedSetQuantityHomEquiv L _ hD j).injective
    funext x
    simp
  right_inv q := by
    funext j x
    simp

end SHIGURE.StackQuantities
