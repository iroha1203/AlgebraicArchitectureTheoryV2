import Formal.SHIGURE.Part6.OverwritePareto.Specified.Kernel
import Formal.SHIGURE.Part6.RepairObservation.Network.NativeProbes
import Formal.SHIGURE.Part6.RepairObservation.Linear.Weighted

/-! # Original network readings before a designated overwrite

## Implementation notes

Construction 21.1 first takes the common kernel of the fixed and
three-cell conditions and then imposes known information. The unknown
point used here belongs to that actual fiber. Only the input term in
(21.20) needs restriction to the kernel. In particular the tests on
the output and the type of written values are unchanged. All readings
are obtained from the original network, before substitution.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V}
  (D : Primitives R P A W)
  (U : Closed W) {I J : Type*} [AddCommGroup I] [Module R I]
  (L : D.input U →ₗ[R] I) (b : I) (q : J → Probe R P A W)
open scoped NNReal ENNReal

/-- Construction 21.1 on the actual known-information fiber. Replacing
a reference edge later does not change how its original value is read. -/
theorem read_on_inputs :
    (fun j (x : {v : D.input U | L v = b}) => D.read x.val.val (q j)) =
      ask {v | L v = b} (fun j => D.query U (q j)) :=
  funext fun j => funext fun x => D.read_query U q x.val j

variable [DecidableEq (Edge V)] (K : Finset (Edge V))
  (sol : ∃ x : {v : D.input U | L v = b}, ∃ a, D.Laws K a x.val.val)

include sol in
/-- Theorem 21.28 on the original observations of Construction 21.1.
Every displacement in the kernel of the known data is tested. -/
theorem overwrite_read_kernel (S : Set J) :
    Selects (observe (fun j (x : {v : D.input U | L v = b}) => D.read x.val.val (q j)) S)
      (fun x => (D.overwriteSystem K).Valid x.val.val) ↔
      L.ker ⊓ (measurement (fun j => D.query U (q j)) S).ker ≤
        ((D.overwriteB K).comp (D.input U).subtype).ker := by
  obtain ⟨x, a, ha⟩ := sol
  let E : Correction R (D.input U) (↥K → A) (W.F → A) :=
    ⟨D.overwriteD K, (D.overwriteB K).comp (D.input U).subtype, D.overwriteBase K⟩
  have hx : E.Solvable x.val :=
    (D.overwrite_solvable_iff K (D.alignment_of_laws K a x.val.val ha) x.val.val).mpr ⟨a, ha⟩
  rw [D.read_on_inputs U L b q]
  exact E.corrects_iff (fun j => D.query U (q j)) (known L b) hx S

include sol in
/-- The price in Proposition 21.30 when each question performs an actual
edge, comparison or parameter reading of Construction 21.1. -/
theorem overwrite_read_cost (c : J → ℝ≥0) :
    adaptiveCost (fun j (x : {v : D.input U | L v = b}) => D.read x.val.val (q j))
      (fun x => (D.overwriteSystem K).Valid x.val.val) c =
      minCost c (covers (fun j => D.query U (q j)) L.ker
        ((D.overwriteB K).comp (D.input U).subtype)) := by
  obtain ⟨x, a, ha⟩ := sol
  let E : Correction R (D.input U) (↥K → A) (W.F → A) :=
    ⟨D.overwriteD K, (D.overwriteB K).comp (D.input U).subtype, D.overwriteBase K⟩
  have hx : E.Solvable x.val :=
    (D.overwrite_solvable_iff K (D.alignment_of_laws K a x.val.val ha) x.val.val).mpr ⟨a, ha⟩
  rw [D.read_on_inputs U L b q]
  exact E.numerical_cost (fun j => D.query U (q j)) c (known L b) hx

section Tower
variable {k : Type*} [Field k] {P A : Type*} [AddCommGroup P] [Module k P]
  [AddCommGroup A] [Module k A] (D : Primitives k P A W)
  (T : Edge V → A ≃ᵃ[k] A) (U : Closed W)
  (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))
  {I : Type*} [AddCommGroup I] [Module k I]
  (L : D.input U →ₗ[k] I) (b : I) (q : J → Probe k P A W)

/-- Theorem 21.28 and Proposition 21.30 in the affine tower of
Chapter 11. Reading its actual selection and comparison arrows yields
the same kernel criterion and the same optimal adaptive price. -/
theorem overwrite_native_queries (S : Set J) (c : J → ℝ≥0)
    (sol : ∃ x : {v : D.input U | L v = b}, ∃ a, D.Laws K a x.val.val) :
    let askNative := fun j (x : {v : D.input U | L v = b}) => D.nativeRead T align x.val.val (q j)
    let B := (D.overwriteB K).comp (D.input U).subtype
    (Selects (observe askNative S) (fun x => (D.overwriteSystem K).Valid x.val.val) ↔
      L.ker ⊓ (measurement (fun j => D.query U (q j)) S).ker ≤ B.ker) ∧
      adaptiveCost askNative (fun x => (D.overwriteSystem K).Valid x.val.val) c =
        minCost c (covers (fun j => D.query U (q j)) L.ker B) := by
  intro askNative B
  have e : askNative = fun j (x : {v : D.input U | L v = b}) => D.read x.val.val (q j) :=
    funext fun j => funext fun x => D.nativeRead_eq T align x.val.val (q j)
  rw [e]
  exact ⟨D.overwrite_read_kernel U L b q K sol S, D.overwrite_read_cost U L b q K sol c⟩

end Tower

end SHIGURE.Ariadne.Network.Primitives
