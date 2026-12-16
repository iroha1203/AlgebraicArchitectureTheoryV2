import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverTransition
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverSquare

/-! # Restriction to the descent category of sheaf structures -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) {sig : Signature.{u}}

/-- The comparison on objects is coherent on all relative tests. -/
def canonical (A : Fiber sig S) : Data C sig where
  toStructureCharts := charts C A
  coherent := by
    intro s
    constructor
    · intro i T a x
      obtain ⟨y, rfl⟩ := ((A.carrier s).val.mapIso a.toBase.op).toEquiv.surjective x
      exact charts_apply C A s a a y
    · intro i j k T a b c x
      obtain ⟨y, rfl⟩ := ((A.carrier s).val.mapIso a.toBase.op).toEquiv.surjective x
      exact (congrArg (((charts C A).carrierCharts s).transitionAt b c)
        (charts_apply C A s a b y)).trans
        ((charts_apply C A s b c y).trans (charts_apply C A s a c y).symm)

/-- The transition of restrictions transports the same global section. -/
theorem canonical_apply (A : Fiber sig S) (s : sig.SortType)
    {i j : C.I₀} {T : Over S} (a : CoverLift C i T) (b : CoverLift C j T)
    (x : (A.carrier s).val.obj (op T)) :
    ((canonical C A).carrierCharts s).transitionAt a b ((A.carrier s).val.map a.toBase.hom.op x) =
      (A.carrier s).val.map b.toBase.hom.op x :=
  charts_apply C A s a b x

/-- Naturality on the base yields the commuting square of restrictions. -/
def onMaps {A B : Fiber sig S} (f : A ⟶ B) : canonical C A ⟶ canonical C B := by
  refine ofTests (fun i => restrictStructureMap (C.f i) f) ?_
  intro s i j T a b x
  obtain ⟨y, rfl⟩ := ((A.carrier s).val.mapIso a.toBase.op).toEquiv.surjective x
  have ha := FunctorToTypes.naturality _ _ (f.onSort s).val a.toBase.hom.op y
  have hb := FunctorToTypes.naturality _ _ (f.onSort s).val b.toBase.hom.op y
  exact (congrArg (((canonical C B).carrierCharts s).transitionAt a b) ha).trans
    ((canonical_apply C B s a b _).trans
      ((congrArg ((f.onSort s).val.app _) (canonical_apply C A s a b y)).trans hb).symm)

/-- Restriction keeps every primitive, including the domain of each partial operation. -/
def comparison (sig : Signature.{u}) : Fiber sig S ⥤ Data C sig where
  obj := canonical C
  map := onMaps C
  map_id A := hom_ext fun i => (restrictStructureFunctor sig (C.f i)).map_id A
  map_comp f g := hom_ext fun i => (restrictStructureFunctor sig (C.f i)).map_comp f g

end SHIGURE.SheafCover
