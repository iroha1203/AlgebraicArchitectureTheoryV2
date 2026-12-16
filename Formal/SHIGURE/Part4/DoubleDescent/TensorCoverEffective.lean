import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverAssembly
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverOperations

/-! # Recovering all tensor primitives on arbitrary quasi-coherent carriers -/

noncomputable section
namespace SHIGURE.TensorCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent RealizationFamilies
universe u v
variable {sig : Signature.{u}} {X Y Z : Scheme.{u}}
variable (cover : FppfCover.{u,v} X) (D : Tests sig cover)

/-- The recovered structure is built with the actual global carriers of Lemma B.4. -/
def global : QuasiCoherentSchemeTensorStructure X sig :=
  gluedStructure cover D (carrier cover D) (carrier_qc cover D) (carrierIso cover D)
    (carrierIso_comm cover D)

/-- Each chart identification preserves every operation and quantity. -/
def chart (i : cover.I₀) :
    schemeStructurePullback (cover.f i) (global cover D) ≅ D.obj i :=
  gluedStructureIso cover D _ _ (carrierIso cover D) (carrierIso_comm cover D) i

/-- Its map on a single carrier is exactly the prescribed module comparison. -/
theorem chart_onSort (i : cover.I₀) (s : sig.SortType) :
    (chart cover D i).hom.hom.onSort s = (carrierIso cover D i s).hom :=
  gluedStructureIso_hom_onSort cover D _ _ (carrierIso cover D) (carrierIso_comm cover D) i s

/-- Present the module comparison on exactly the carrier selected by
the forgetful functor, to use naturality before forgetting operations. -/
private def comparisonAt (s : sig.SortType) :
    (fppfModuleComparison cover).obj
      ((carrierFunctor (sig := sig) X s).obj (global cover D)) ≅ carrierData cover D s :=
  (fppfModuleComparison cover).mapIso (ObjectProperty.isoMk _ (Iso.refl _)) ≪≫
    carrierComparisonIso cover D s

/-- The change of presentation above acts as the identity on the chart. -/
private theorem comparisonAt_hom (i : cover.I₀) (s : sig.SortType) :
    ((comparisonAt cover D s).hom.hom i).hom = (carrierIso cover D i s).hom := by
  change (Scheme.Modules.pullback (cover.f i)).map (𝟙 _) ≫
    (carrierIso cover D i s).hom = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The recovered structure isomorphisms satisfy the original comparison
square on every overlap test, including repeated indices. -/
theorem chart_comm (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (schemeStructurePullbackFunctor p).map (chart cover D i).hom ≫ D.hom q p r hp hr =
      ((comparison sig cover).obj (global cover D)).hom q p r hp hr ≫
        (schemeStructurePullbackFunctor r).map (chart cover D j).hom := by
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  change (Scheme.Modules.pullback p).map ((chart cover D i).hom.hom.onSort s) ≫
      (D.hom q p r hp hr).hom.onSort s =
    (((comparison sig cover).obj (global cover D)).hom q p r hp hr).hom.onSort s ≫
      (Scheme.Modules.pullback r).map ((chart cover D j).hom.hom.onSort s)
  rw [chart_onSort, chart_onSort, tensor_canonical_hom_carrier cover.f (global cover D)]
  have h := PolynomialRealizations.moduleDatumMap_comm cover
    (comparisonAt cover D s).hom q p r hp hr
  rw [comparisonAt_hom, comparisonAt_hom] at h
  exact h

/-- The assembled tensor structure recovers the full original descent datum. -/
def effective : (comparison sig cover).obj (global cover D) ≅ D :=
  DescentData.isoMk (chart cover D) (by
    intro Y q i j p r hp hr
    exact chart_comm cover D q p r hp hr)

end SHIGURE.TensorCover
