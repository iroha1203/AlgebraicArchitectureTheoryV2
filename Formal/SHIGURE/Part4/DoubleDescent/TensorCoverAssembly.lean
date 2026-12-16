import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverCarriers
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Simultaneous carrier assembly for Theorem 10.3 -/

noncomputable section
namespace SHIGURE.TensorCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent RealizationFamilies
universe u v
variable {sig : Signature.{u}} {X Y Z : Scheme.{u}}

/-- Choose the quasi-coherent module supplied by effective module descent. -/
private def preimage {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : Tests sig cover) (s : sig.SortType) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objPreimage (carrierData cover D s)

/-- Retain the actual module underlying the chosen global carrier. -/
def carrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : Tests sig cover) (s : sig.SortType) : X.Modules :=
  (preimage cover D s).obj

/-- The chosen descended carrier is quasi-coherent. -/
theorem carrier_qc {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : Tests sig cover) (s : sig.SortType) :
    IsQuasiCoherentModule (carrier cover D s) :=
  (preimage cover D s).property

/-- The literal module presentation identifies with the chosen QC object. -/
private def carrierToInverseIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : Tests sig cover) (s : sig.SortType) :
    (⟨carrier cover D s,
      carrier_qc cover D s⟩ :
        quasiCoherentModulesPseudofunctor.obj (.mk (op X))) ≅
      preimage cover D s :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- Effective module descent identifies the chosen global carrier with its datum. -/
private def preimageComparisonIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : Tests sig cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj (preimage cover D s) ≅
      carrierData cover D s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objObjPreimageIso (carrierData cover D s)

/-- The actual comparison counit has a literal QC object as its source.
The intervening comparison is the identity on the underlying module. -/
def carrierComparisonIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : Tests sig cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj
      ⟨carrier cover D s,
        carrier_qc cover D s⟩ ≅
      carrierData cover D s :=
  (fppfModuleComparison cover).mapIso (carrierToInverseIso cover D s) ≪≫
    preimageComparisonIso cover D s

/-- The restriction of the descended carrier identifies with the original
local carrier, through the canonical comparison counit. -/
def carrierIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : Tests sig cover) (i : cover.I₀) (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f i)).obj (carrier cover D s) ≅
      (D.obj i).obj.carrier s := by
  exact (ObjectProperty.ι _).mapIso ((fppfModuleDescentEvaluation cover i).mapIso
    (carrierComparisonIso cover D s))

/-- Expose the module component of the canonical QC comparison transition. -/
private theorem canonicalModuleTransition_asComparison {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (M : X.Modules) (hM : IsQuasiCoherentModule M)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover M hM q p r hp hr =
      (((fppfModuleComparison cover).obj ⟨M, hM⟩).hom q p r hp hr).hom := by
  rfl

/-- The counit carrier identifications respect every overlap transition
of the original structured descent datum. -/
theorem carrierIso_comm {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : Tests sig cover) (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j) (hp : p ≫ cover.f i = q)
    (hr : r ≫ cover.f j = q) (s : sig.SortType) :
    (Scheme.Modules.pullback p).map (carrierIso cover D i s).hom ≫
      transition cover D q p r hp hr s =
    canonicalModuleTransition cover (carrier cover D s)
        (carrier_qc cover D s) q p r hp hr ≫
      (Scheme.Modules.pullback r).map (carrierIso cover D j s).hom := by
  have h := PolynomialRealizations.moduleDatumMap_comm cover
    (carrierComparisonIso cover D s).hom q p r hp hr
  exact h.trans (congrArg (fun t => t ≫ (Scheme.Modules.pullback r).map
    (carrierIso cover D j s).hom)
    (canonicalModuleTransition_asComparison cover (carrier cover D s)
      (carrier_qc cover D s) q p r hp hr).symm)

end SHIGURE.TensorCover
