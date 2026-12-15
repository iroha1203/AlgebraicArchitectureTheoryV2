import Formal.SHIGURE.Part4.HomologicalFoundations.DerivedLimit
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerSequence
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol
import Mathlib.LinearAlgebra.Prod

/-!
# A connecting map detecting the alternating protocol (C.4 and Proposition 13.7)

Implementation notes. Homogenizing the affine recurrence gives a rank-two
middle term. We subtract the input times the homogeneous coordinate, so the
shift of the lift (0,1) has first component equal to the input.
-/

namespace SHIGURE.CountableTower.Tower

open CategoryTheory

/-- The homogeneous tower of Proposition 13.7. -/
def doubleTower : Tower ℤ := ⟨fun _ => ModuleCat.of ℤ ℤ, doubling ℤ⟩

/-- A fixed homogeneous coordinate. -/
def constantTower : Tower ℤ := ⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => LinearMap.id⟩

/-- Homogenize a right hand side in (13.4). -/
def extensionTower (a : ℕ → ℤ) : Tower ℤ where
  obj _ := ModuleCat.of ℤ (ℤ × ℤ)
  step n := ((doubling ℤ n).comp (LinearMap.fst ℤ ℤ ℤ) -
    a n • LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ)

/-- A stagewise split sequence with the prescribed off-diagonal transition. -/
def protocolSequence (a : ℕ → ℤ) : SES doubleTower (extensionTower a) constantTower where
  i := ⟨fun _ => LinearMap.inl ℤ ℤ ℤ, fun n x => by
    change (doubling ℤ n x, (0 : ℤ)) = (doubling ℤ n x - a n • (0 : ℤ), 0)
    simp⟩
  p := ⟨fun _ => LinearMap.snd ℤ ℤ ℤ, fun _ _ => rfl⟩
  mono _ := fun _ _ e => congrArg Prod.fst e
  epi _ x := ⟨(0, x), rfl⟩
  exact _ := by
    rintro ⟨x, y⟩
    change y = 0 ↔ ∃ t : ℤ, (t, (0 : ℤ)) = (x, y)
    simp [eq_comm]

/-- The section at which the connecting map reads off the given class. -/
def unitSection : constantTower.L := ⟨fun _ => (1 : ℤ), funext fun _ => sub_self (1 : ℤ)⟩

/-- C.4, the connecting homomorphism sends 1 to the protocol class. -/
theorem protocol_delta (a : ℕ → ℤ) :
    (protocolSequence a).delta unitSection =
      (Submodule.Quotient.mk a : LimOne (doubling ℤ)) := by
  apply connecting_eq _ _ _ _ _ _ (fun _ => ((0 : ℤ), (1 : ℤ))) rfl
  funext n
  change (a n, (0 : ℤ)) = ((0 : ℤ) - (doubling ℤ n 0 - a n • (1 : ℤ)), (1 : ℤ) - 1)
  simp

/-- A nonzero connecting map on the concrete short exact sequence of towers. -/
theorem alternating_delta_ne_zero :
    (protocolSequence alternating).delta unitSection ≠ 0 := by
  rw [protocol_delta]
  exact alternating_class_ne_zero

/-- In contrast, the zero input yields a lift of the same section. -/
theorem zero_delta :
    (protocolSequence 0).delta unitSection = 0 := by
  rw [protocol_delta]
  exact zero_class ℤ

/-- The components of the identity cannot intertwine the double and
constant towers, although the stage modules agree. -/
theorem identity_not_compatible :
    ¬∃ f : doubleTower ⟶ constantTower, ∀ n (x : ℤ), f.app n x = x := by
  rintro ⟨f, hf⟩
  have h := f.comm 0 (1 : ℤ)
  change f.app 0 (doubling ℤ 0 1) = f.app 1 (1 : ℤ) at h
  rw [hf, hf, doubling_apply, mul_one] at h
  exact (by decide : (2 : ℤ) ≠ 1) h

/-- Replacing the first inclusion by the map to twice its value loses
exactness in the middle even though this map is still injective. -/
theorem doubled_inclusion_not_exact (a : ℕ → ℤ) (n : ℕ) :
    ¬Function.Exact (((protocolSequence a).i.app n).comp (doubling ℤ n))
      ((protocolSequence a).p.app n) := by
  intro he
  obtain ⟨t, ht⟩ := (he ((1 : ℤ), (0 : ℤ))).mp rfl
  have h : doubling ℤ n t = 1 := congrArg Prod.fst ht
  rw [doubling_apply] at h
  omega

/-- Connecting operations cannot assign the nonzero alternating obstruction
to the unit section of the split sequence. -/
theorem split_excludes_alternating
    (d : Connecting (limFunctor (R := ℤ)) limOneFunctor) :
    d.δ (protocolSequence 0) unitSection ≠
      (Submodule.Quotient.mk alternating : LimOne (doubling ℤ)) := by
  obtain ⟨y, hy⟩ := (exact_mapL_connecting _ _ (protocolSequence 0).mono
    (protocolSequence 0).epi (protocolSequence 0).exact unitSection).mp zero_delta
  rw [← hy]
  exact fun h => alternating_class_ne_zero (h.symm.trans (d.zero (protocolSequence 0) y))

/-- The degree-zero and degree-one comparison works on the actual protocol.
Taking α to be the identity recovers the specified nonzero class. -/
theorem extension_detects_alternating :
    ((shiftConnecting ℤ).extend (𝟙 _)).app doubleTower
      ((protocolSequence alternating).delta unitSection) ≠ 0 := by
  rw [Connecting.extend_delta]
  exact alternating_delta_ne_zero

end SHIGURE.CountableTower.Tower
