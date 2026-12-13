import Formal.SHIGURE.Part2.Recovery.CopyingRepresentations
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CopyingTriplesWithoutPrimitives

/-! # Relabeling constant copying carriers and recovering the represented sheaf map -/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying

/-- An equivalence of original labels gives an actual isomorphism of their constant carrier sheaves. -/
def constantLabelIso {S : Scheme.{u}} {X Y : Type u} (a : X ≃ Y) :
    constantCarrier S X ≅ constantCarrier S Y where
  hom := constantCarrierMap S a
  inv := constantCarrierMap S a.symm
  hom_inv_id := by
    ext T xs
    apply LocallyConstant.ext
    intro t
    change a.symm (a ((show LocallyConstant T.unop.left X from xs) t)) = _
    exact a.symm_apply_apply _
  inv_hom_id := by
    ext T xs
    apply LocallyConstant.ext
    intro t
    change a (a.symm ((show LocallyConstant T.unop.left Y from xs) t)) = _
    exact a.apply_symm_apply _

/-- Any actual carrier-sheaf isomorphism gives an actual isomorphism of these empty-primitive endpoint models. -/
def noOpsEndpointIso {S : Scheme.{u}} {X Y : Type u}
    (a : constantCarrier S X ≅ constantCarrier S Y) :
    noOpsEndpoint S X ≅ noOpsEndpoint S Y where
  hom := ObjectProperty.homMk {
    onSort := fun _ => a.hom
    preservesTotal := fun f => PEmpty.elim f
    preservesRelation := fun r => PEmpty.elim r
    preservesDomain := fun p => PEmpty.elim p
    preservesPartial := fun p => PEmpty.elim p
    preservesQuantity := fun q => PEmpty.elim q }
  inv := ObjectProperty.homMk {
    onSort := fun _ => a.inv
    preservesTotal := fun f => PEmpty.elim f
    preservesRelation := fun r => PEmpty.elim r
    preservesDomain := fun p => PEmpty.elim p
    preservesPartial := fun p => PEmpty.elim p
    preservesQuantity := fun q => PEmpty.elim q }
  hom_inv_id := ObjectProperty.hom_ext _ (SheafStructure.Hom.ext (funext (fun _ => a.hom_inv_id)))
  inv_hom_id := ObjectProperty.hom_ext _ (SheafStructure.Hom.ext (funext (fun _ => a.inv_hom_id)))

/-- Relabeling the whole original sheaf arrow retains the actual arrow between the independently relabeled endpoints. -/
def relabelSheafMap {S : Scheme.{u}} {X Y X' Y' : Type u}
    (h : constantCarrier S X ⟶ constantCarrier S Y)
    (a : constantCarrier S X ≅ constantCarrier S X')
    (b : constantCarrier S Y ≅ constantCarrier S Y') :
    constantCarrier S X' ⟶ constantCarrier S Y' := a.inv ≫ h ≫ b.hom

/-- Relabeling is an actual original mixed comparison, with its whole actual sheaf square. -/
def relabelTripleComparison {S : Scheme.{u}} {X Y X' Y' : Type u}
    (h : constantCarrier S X ⟶ constantCarrier S Y)
    (a : constantCarrier S X ≅ constantCarrier S X')
    (b : constantCarrier S Y ≅ constantCarrier S Y') :
    CopyingTheory.PrimitiveComparison (noOpsTriple h) (noOpsTriple (relabelSheafMap h a b)) where
  sourceIso := noOpsEndpointIso a
  targetIso := noOpsEndpointIso b
  comm s := by
    change a.hom ≫
        (show constantCarrier S X' ⟶ constantCarrier S Y' from
          (noOpsTriple (relabelSheafMap h a b)).comparison.val s) =
      (show constantCarrier S X ⟶ constantCarrier S Y from (noOpsTriple h).comparison.val s) ≫ b.hom
    have left := congrArg (fun k : constantCarrier S X' ⟶ constantCarrier S Y' => a.hom ≫ k)
      (noOpsTriple_rawMap (relabelSheafMap h a b) s)
    have right := congrArg (fun k : constantCarrier S X ⟶ constantCarrier S Y => k ≫ b.hom)
      (noOpsTriple_rawMap h s)
    have middle : a.hom ≫ relabelSheafMap h a b = h ≫ b.hom := by
      change a.hom ≫ a.inv ≫ h ≫ b.hom = h ≫ b.hom
      exact a.hom_inv_id_assoc _
    exact left.trans (middle.trans right.symm)

/-- Reading the actual scheme representation of a constant-carrier arrow recovers the entire original sheaf arrow. -/
theorem constantSchemeSheafMap_readMap {S : Scheme.{u}} {X Y : Type u}
    (h : constantCarrier S X ⟶ constantCarrier S Y) :
    constantSchemeSheafMap ((RelativeRepresentation.constant S X).readMap
      (RelativeRepresentation.constant S Y) h) = h := by
  have points := (RelativeRepresentation.constant S X).readMap_points
    (RelativeRepresentation.constant S Y) h
  unfold constantSchemeSheafMap
  rw [points]
  simp only [RelativeRepresentation.constant, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end SHIGURE.SemanticChanges.BooleanCopying
