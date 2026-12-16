import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverCarriers
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-!
# Gluing tensor operations on the carriers of Theorem 10.3

## Implementation notes

Fix the carriers and their compatible identifications supplied by module
descent. Applying the operation theorem of Part II separately to each
primitive map keeps these carriers unchanged. Descending a realization
of Chapter 6 as a whole would require a prescribed rank at every sort.
-/

noncomputable section
namespace SHIGURE.TensorCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent RealizationFamilies
universe u v
variable {sig : Signature.{u}} {X Y Z : Scheme.{u}}

variable (cover : FppfCover.{u,v} X) (D : Tests sig cover)
  (E : sig.SortType → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s))
  (e : ∀ i s, (Scheme.Modules.pullback (cover.f i)).obj (E s) ≅ localCarrier cover D i s)
  (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (s : sig.SortType),
    (Scheme.Modules.pullback p).map (e i s).hom ≫ transition cover D q p r hp hr s =
      canonicalModuleTransition cover (E s) (hE s) q p r hp hr ≫
        (Scheme.Modules.pullback r).map (e j s).hom)

include comm in
/-- For Theorem 10.3, preservation by each transition in `D` descends a
total operation on the given carriers, including a specified element. -/
private theorem exists_glued_total (op : sig.Total) :
    ∃ a : tensorModules E (sig.totalArity op).inputs ⟶ E (sig.totalArity op).output,
      ∀ i, ((tensorModulesPullbackIso (cover.f i) E hE (sig.totalArity op).inputs).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map a) ≫ (e i (sig.totalArity op).output).hom =
      tensorModulesMap (fun s => (e i s).hom) (sig.totalArity op).inputs ≫
        (D.obj i).obj.total op := by
  refine exists_operation_of_fppf_carrier_isomorphisms cover E hE (localCarrier cover D)
    (fun i => (D.obj i).property) e (sig.totalArity op).inputs (sig.totalArity op).output
    (fun i => (D.obj i).obj.total op) (transition cover D) comm ?_
  intro Y q i j p r hp hr
  rw [← Category.assoc]
  exact (D.hom q p r hp hr).hom.preservesTotal op

include comm in
/-- For Theorem 10.3, the quantity square of each transition in `D`
gives the compatibility required by the same finite tensor comparison. -/
private theorem exists_glued_quantity (op : sig.Quantity) :
    ∃ a : tensorModules E (sig.quantityArity op).inputs ⟶ E (sig.quantityArity op).output,
      ∀ i, ((tensorModulesPullbackIso (cover.f i) E hE (sig.quantityArity op).inputs).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map a) ≫ (e i (sig.quantityArity op).output).hom =
      tensorModulesMap (fun s => (e i s).hom) (sig.quantityArity op).inputs ≫
        (D.obj i).obj.quantity op := by
  refine exists_operation_of_fppf_carrier_isomorphisms cover E hE (localCarrier cover D)
    (fun i => (D.obj i).property) e (sig.quantityArity op).inputs (sig.quantityArity op).output
    (fun i => (D.obj i).obj.quantity op) (transition cover D) comm ?_
  intro Y q i j p r hp hr
  rw [← Category.assoc]
  exact (D.hom q p r hp hr).hom.preservesQuantity op

/-- The primitive tensor structure of Setting 10.1 on the quasi-coherent
carriers identified with the local ones by `e`. -/
def gluedStructure : QuasiCoherentSchemeTensorStructure X sig :=
  ⟨{ carrier := E
     total op := (exists_glued_total cover D E hE e comm op).choose
     quantity op := (exists_glued_quantity cover D E hE e comm op).choose }, hE⟩

/-- The carrier projection of the construction in Theorem 10.3 retains
the original global module at every sort. -/
theorem gluedStructure_carrier (s : sig.SortType) :
    (gluedStructure cover D E hE e comm).obj.carrier s = E s := rfl

/-- The local carrier identifications of Theorem 10.3 and their inverses
preserve all total operations and quantities after gluing. -/
def gluedStructureIso (i : cover.I₀) :
    schemeStructurePullback (cover.f i) (gluedStructure cover D E hE e comm) ≅ D.obj i :=
  ObjectProperty.isoMk _ (schemeStructureIsoOfCarriers (e i)
    (fun op => (exists_glued_total cover D E hE e comm op).choose_spec i)
    (fun op => (exists_glued_quantity cover D E hE e comm op).choose_spec i))

/-- Carrier formula for checking the overlap square of the glued isomorphism. -/
theorem gluedStructureIso_hom_onSort (i : cover.I₀) (s : sig.SortType) :
    (gluedStructureIso cover D E hE e comm i).hom.hom.onSort s = (e i s).hom := rfl

/-- The local inverse of Theorem 10.3 induces the original inverse carrier map. -/
theorem gluedStructureIso_inv_onSort (i : cover.I₀) (s : sig.SortType) :
    (gluedStructureIso cover D E hE e comm i).inv.hom.onSort s = (e i s).inv := rfl

end SHIGURE.TensorCover
