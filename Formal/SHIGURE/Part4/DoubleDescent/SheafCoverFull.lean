import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverComparison

/-!
# Recovery of all sheaf structure maps in Theorem 10.3

On restrictions of global structures, the square of Definition 10.2 identifies
the values of the local arrows on each common test. This gives exactly the
overlap equations used for gluing structure maps in Part II.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section
namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) {sig : Signature.{u}}

/-- Reading the output of Part II's `chartApply` back on the lifted test
recovers the local value because the underlying test is unchanged. -/
private theorem map_chartApply {F G : ZariskiSheaf S} {i : C.I₀} {T : Over S}
    (f : (Scheme.zariskiTopology.overMapPullback (Type u) (C.f i)).obj F ⟶
      (Scheme.zariskiTopology.overMapPullback (Type u) (C.f i)).obj G)
    (a : CoverLift C i T) (x : F.val.obj (op T)) :
    G.val.map a.toBase.hom.op (chartApply f a x) =
      f.val.app (op a.test) (F.val.map a.toBase.hom.op x) := by
  unfold chartApply
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
    FunctorToTypes.map_id_apply]

/-- The square of Definition 10.2 gives the same output in either chart
after transporting the local values back to their common test. -/
private theorem chartApply_eq {A B : Fiber sig S} (f : canonical C A ⟶ canonical C B)
    (s : sig.SortType) {i j : C.I₀} {T : Over S} (a : CoverLift C i T) (b : CoverLift C j T)
    (x : (A.carrier s).val.obj (op T)) :
    chartApply (F := A.carrier s) (G := B.carrier s) ((f.app i).onSort s) a x =
      chartApply (F := A.carrier s) (G := B.carrier s) ((f.app j).onSort s) b x := by
  apply (ConcreteCategory.bijective_of_isIso ((B.carrier s).val.map b.toBase.hom.op)).1
  have ha := map_chartApply C (F := A.carrier s) (G := B.carrier s) ((f.app i).onSort s) a x
  have hb := map_chartApply C (F := A.carrier s) (G := B.carrier s) ((f.app j).onSort s) b x
  refine ((canonical_apply C B s a b _).symm.trans
    (congrArg (((canonical C B).carrierCharts s).transitionAt a b) ha)).trans
      (Eq.trans ?_ hb.symm)
  exact ((carrierArrow f s).commute a b ((A.carrier s).val.map a.toBase.hom.op x)).trans
    (congrArg (((carrierArrow f s).onChart j).val.app (op b.test)) (canonical_apply C A s a b x))

/-- Theorem 10.3 for arrows over the Zariski cover of Setting 10.1.
Every compatible family of primitive structure maps has a unique global lift. -/
theorem existsUnique_preimage {A B : Fiber sig S}
    (f : (comparison C sig).obj A ⟶ (comparison C sig).obj B) :
    ∃! m : A ⟶ B, (comparison C sig).map m = f := by
  obtain ⟨m, hm, hu⟩ := existsUnique_structureMap_ofOverlaps (C := C) (A := A) (B := B)
    (fun i => f.app i) (by
      intro s i j T p hp x
      exact chartApply_eq C (A := A) (B := B) f s _ _ x)
  refine ⟨m, hom_ext hm, fun g h => hu g ?_⟩
  intro i
  exact congrArg (fun k => k.app i) h

variable (sig)

/-- Existence in Theorem 10.3 applies to all arrows of Definition 10.2. -/
instance comparisonFull : (comparison C sig).Full where
  map_surjective f := (existsUnique_preimage C f).exists

/-- Uniqueness in Theorem 10.3 detects equality on the given Zariski cover. -/
instance comparisonFaithful : (comparison C sig).Faithful where
  map_injective := by
    intro A B f g h
    exact (existsUnique_preimage C ((comparison C sig).map g)).unique h rfl

end SHIGURE.SheafCover
