import Formal.SHIGURE.Part7.LocalReconstruction.AffineCopyingRows
import Mathlib.Data.ZMod.Basic

/-! # Recovering a copying coefficient from the output on the base algebra

## Implementation notes

The identity algebra already tests every prime of the base. Equation
(22.3) distinguishes the canonical idempotent from other elements with
the same basic open. The last example keeps the actual test graph fixed
and varies only the proposed coefficient in a nonreduced ring.
-/

namespace SHIGURE.Reconstruction.AffineTests.Split

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X Y : Type u}

/-- Read the output of the graph at a constant section of the identity test. -/
def baseOutput (d : SheafGraph (carrier R X) (carrier R Y)) (x : X) :
    LocallyConstant (Spec (CommRingCat.of R)) Y :=
  SheafGraph.value d (op (op (Under.mk (𝟙 (CommRingCat.of R))))) (LocallyConstant.const _ x)

/-- On the base algebra the structural map does not move the tested prime. -/
theorem baseOutput_iff (d : SheafGraph (carrier R X) (carrier R Y)) (x : X)
    (p : PrimeSpectrum R) (y : Y) :
    baseOutput d x p = y ↔ p ∈ PrimeSpectrum.basicOpen ((rows R X Y d).val x y) := by
  have h := output_iff d (op (Under.mk (𝟙 (CommRingCat.of R))))
    (LocallyConstant.const _ x) p y
  have e : ((spectrum _).obj (op (Under.mk (𝟙 (CommRingCat.of R))))).hom =
      𝟙 (Spec (CommRingCat.of R)) := Spec.map_id _
  rw [e] at h
  exact h

/-- Equation (22.3) and the output on this one algebra characterize every
coefficient, for arbitrary input and output types. -/
theorem coefficient_iff (d : SheafGraph (carrier R X) (carrier R Y)) (x : X) (y : Y) (a : R) :
    a = (rows R X Y d).val x y ↔
      IsIdempotentElem a ∧
        ∀ p : PrimeSpectrum R, baseOutput d x p = y ↔ p ∈ PrimeSpectrum.basicOpen a := by
  have hi : IsIdempotentElem ((rows R X Y d).val x y) := ((rows R X Y d).property x).1 y
  constructor
  · rintro rfl
    exact ⟨hi, fun p => baseOutput_iff d x p y⟩
  · rintro ⟨ha, hout⟩
    exact idempotent_eq_of_basicOpen_iff ha hi fun p =>
      (hout p).symm.trans (baseOutput_iff d x p y)

/-- The outputs of constant sections at the identity algebra separate
graphs on all test algebras, even with infinite state sets. -/
theorem baseOutput_injective :
    Function.Injective (baseOutput (R := R) (X := X) (Y := Y)) := by
  intro d e h
  apply (rows R X Y).injective
  refine Subtype.ext (funext fun x => Finsupp.ext fun y => ?_)
  apply (coefficient_iff e x y _).mpr
  refine ⟨((rows R X Y d).property x).1 y, fun p => ?_⟩
  rw [← h]
  exact baseOutput_iff d x p y

/-- Restriction of the constant false output to all algebras over the ring of order four. -/
def falseGraph : SheafGraph (carrier (ZMod 4) Unit) (carrier (ZMod 4) Bool) :=
  graphs _ _ _ (SheafGraph.read
    (constantCarrierMap (Spec (CommRingCat.of (ZMod 4))) (fun _ => false)))

/-- Zero is the actual coefficient for true. The candidate two predicts
exactly the same output at every prime but violates idempotence. -/
theorem nilpotent_candidate :
    (rows (ZMod 4) Unit Bool falseGraph).val () true = 0 ∧
      (∀ p : PrimeSpectrum (ZMod 4),
        baseOutput falseGraph () p = true ↔ p ∈ PrimeSpectrum.basicOpen (2 : ZMod 4)) ∧
      (2 : ZMod 4) ≠ (rows (ZMod 4) Unit Bool falseGraph).val () true := by
  have hv (p : PrimeSpectrum (ZMod 4)) : baseOutput falseGraph () p = false := by
    rw [baseOutput, falseGraph, graphs_value, SheafGraph.value_read]
    rfl
  have hz : (0 : ZMod 4) = (rows (ZMod 4) Unit Bool falseGraph).val () true := by
    refine (coefficient_iff _ _ _ _).mpr ⟨IsIdempotentElem.zero, fun p => ?_⟩
    simp [hv]
  have hn : IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
  refine ⟨hz.symm, fun p => ?_, ?_⟩
  · simp [hv, (PrimeSpectrum.basicOpen_eq_bot_iff _).mpr hn]
  · intro h
    exact (by decide : (2 : ZMod 4) * 2 ≠ 2) ((coefficient_iff _ _ _ _).mp h).1

end

end SHIGURE.Reconstruction.AffineTests.Split
