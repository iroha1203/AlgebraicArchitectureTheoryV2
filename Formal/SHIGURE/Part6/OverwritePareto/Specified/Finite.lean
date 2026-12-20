import Formal.SHIGURE.Part6.OverwritePareto.Specified.Comparison
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # Testing a kernel inclusion by finite scalar menus

## Implementation notes

The converse in Proposition 21.30 needs only the finitely many scalar
coordinates of the face array in (21.19). We take coordinates in the
common finite free module and enumerate pairs of faces and coordinates.
This works over the integers as well as fields and imposes no finiteness
condition on the original input space. Reindexing by a lifted finite
type permits candidate menus in any universe.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V)) (K' : Finset (Edge V))
variable (N : Submodule R P) (v₀ : P)
  (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val)
  (sol' : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K' a x.val)
  [Finite W.F] [Module.Free R A] [Module.Finite R A]

universe j

/-- The finite scalar readings used in the converse of Proposition
21.30 have exactly the kernel of the effective input operator. -/
theorem exists_overwrite_rows :
    ∃ J : Type j, Finite J ∧ ∃ q : J → P →ₗ[R] R,
      (measurement q Set.univ).ker = (D.overwriteB K).ker := by
  letI := Fintype.ofFinite W.F
  let b := (Module.Free.chooseBasis R A).equivFun
  let e := (Fintype.equivFin (W.F × Module.Free.ChooseBasisIndex R A)).symm
  let J := ULift.{j} (Fin (Fintype.card (W.F × Module.Free.ChooseBasisIndex R A)))
  let q := fun i : J => (LinearMap.proj (e i.down).2).comp
    (b.toLinearMap.comp ((LinearMap.proj (e i.down).1).comp (D.overwriteB K)))
  refine ⟨J, inferInstance, q, ?_⟩
  ext n
  rw [measurement_zero, LinearMap.mem_ker]
  constructor
  · intro h
    funext f
    apply b.injective
    rw [Pi.zero_apply, map_zero]
    funext i
    have hv := h ⟨e.symm (f, i)⟩ (Set.mem_univ _)
    change b (D.overwriteB K n (e (e.symm (f, i))).1) (e (e.symm (f, i))).2 = 0 at hv
    rw [e.apply_symm_apply] at hv
    exact hv
  · intro h i _
    change b (D.overwriteB K n (e i.down).1) (e i.down).2 = 0
    rw [h, Pi.zero_apply, map_zero, Pi.zero_apply]

include sol sol' in
/-- Proposition 21.30, both directions for all finite scalar menus.
It is enough to test the full set of coordinates of the first operator
in the reverse direction, regardless of the two soluble inputs. -/
theorem overwrite_ker_iff_finite :
    ((D.overwriteB K).comp N.subtype).ker ≤ ((D.overwriteB K').comp N.subtype).ker ↔
      ∀ (J : Type j) [Finite J] (q : J → P →ₗ[R] R),
        {S : Set J | Selects (observe (ask {v | v - v₀ ∈ N} q) S)
          (fun x => (D.overwriteSystem K).Valid x.val)} ⊆
        {S : Set J | Selects (observe (ask {v | v - v₀ ∈ N} q) S)
          (fun x => (D.overwriteSystem K').Valid x.val)} := by
  constructor
  · intro h J _ q
    exact D.overwrite_selects_subset K K' N v₀ sol sol' h q
  · intro h
    obtain ⟨J, hJ, q, e⟩ : ∃ J : Type j, Finite J ∧ ∃ q : J → P →ₗ[R] R,
      (measurement q Set.univ).ker = (D.overwriteB K).ker := D.exists_overwrite_rows K
    have hk := (D.overwrite_selects_iff K N v₀ sol q Set.univ).mpr
      (by rw [e]; exact inf_le_right)
    have hk' := (D.overwrite_selects_iff K' N v₀ sol' q Set.univ).mp
      (h J q hk)
    rw [e] at hk'
    exact fun n hn => hk' ⟨n.property, hn⟩

end SHIGURE.Ariadne.Network.Primitives
