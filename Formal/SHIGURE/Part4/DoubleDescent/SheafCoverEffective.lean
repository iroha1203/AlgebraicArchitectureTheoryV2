import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverInverse

/-! # Effective Zariski descent for primitive sheaf structures in Theorem 10.3 -/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section
namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} {C : Scheme.OpenCover.{u} S} {sig : Signature.{u}}

/-- Transporting a matching section to a lifted test and evaluating the chart
isomorphism reads the section on that lift. -/
private theorem restrictGlueIso_lift (D : Data C sig) (s : sig.SortType)
    {i : C.I₀} {T : Over S} (a : CoverLift C i T)
    (x : ((D.glue D.coherent).carrier s).val.obj (op T)) :
    ((D.restrictGlueIso D.coherent i).hom.onSort s).val.app (op a.test)
        (((D.glue D.coherent).carrier s).val.map a.toBase.hom.op x) =
      (D.carrierCharts s).readChart a x := by
  have h := (D.carrierCharts s).readChart_natural a (CoverLift.ofTest a.test) a.toBase.hom x
  have e : a.map (CoverLift.ofTest a.test) a.toBase.hom = 𝟙 a.test :=
    Over.OverMorphism.ext rfl
  rw [e] at h
  exact h.trans (FunctorToTypes.map_id_apply _ _)

/-- The chart isomorphisms commute with the original transitions on every overlap. -/
private def effectiveHom (D : Data C sig) : (comparison C sig).obj (D.glue D.coherent) ⟶ D := by
  refine ofTests (A := canonical C (D.glue D.coherent)) (B := D)
    (fun i => (D.restrictGlueIso D.coherent i).hom) ?_
  intro s i j T a b x
  have hx : ∃ y, ((D.glue D.coherent).carrier s).val.map a.toBase.hom.op y = x :=
    (((D.glue D.coherent).carrier s).val.mapIso a.toBase.op).toEquiv.surjective x
  obtain ⟨y, rfl⟩ := hx
  have h := congrArg (((D.restrictGlueIso D.coherent j).hom.onSort s).val.app (op b.test))
    (canonical_apply C (D.glue D.coherent) s a b y)
  exact (congrArg ((D.carrierCharts s).transitionAt a b) (restrictGlueIso_lift D s a y)).trans
    ((D.restrictGlue_transition D.coherent a b s y).trans
      (h.trans (restrictGlueIso_lift D s b y)).symm)

/-- Restricting the glued primitive structure recovers the given descent datum. -/
def effective (D : Data C sig) : (comparison C sig).obj (D.glue D.coherent) ≅ D := by
  letI : IsIso (effectiveHom D) := (isIso_iff (effectiveHom D)).mpr
    (fun i => (D.restrictGlueIso D.coherent i).isIso_hom)
  exact asIso (effectiveHom D)

/-- The comparison with the original datum uses the matching sheaf isomorphism
on each chart. -/
@[simp] theorem effective_hom_app (D : Data C sig) (i : C.I₀) :
    (effective D).hom.app i = (D.restrictGlueIso D.coherent i).hom := rfl

end SHIGURE.SheafCover
