import Formal.SHIGURE.Part6.OverwritePareto.Specified.Answers

/-! # Additional rows and slope choices in Theorem 21.28

## Implementation notes

Extra affine equations have the same unknown array, so they are stacked
using a product of residual modules. The slope choice is different.
When the output includes the slopes, a single pair of slopes and values
must work on a whole observation fiber. Its equation and kernel use
the path products computed with those particular slopes. Failure tests
all the choices, as required by the common candidate condition of §20.3.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
variable (N : Submodule R P) (v₀ : P)
  {I : Type*} [AddCommGroup I] [Module R I] (O : P →ₗ[R] I)

/-- Supplement to Theorem 21.28. Additional affine permission rows are
tested together with all primitive laws, also in the failure branch.
Their input coefficients contribute to the kernel in (21.21). -/
theorem overwrite_constrained_kernel {Y : Type*} [AddCommGroup Y] [Module R Y]
    (L : (↥K → A) →ₗ[R] Y) (b : Y) (B : P →ₗ[R] Y)
    (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val ∧ L a = b + B x.val) :
    Selects (fun x : {v : P | v - v₀ ∈ N} => O x.val) (fun x (z : Option (↥K → A)) =>
      z.elim (¬ ∃ a, D.Laws K a x.val ∧ L a = b + B x.val)
        (fun a => D.Laws K a x.val ∧ L a = b + B x.val)) ↔
      N ⊓ O.ker ≤ ((D.overwriteB K).prod B).ker := by
  obtain ⟨x, a, ha, he⟩ := sol
  let E : Correction R P (↥K → A) ((W.F → A) × Y) :=
    ⟨(D.overwriteD K).prod L, (D.overwriteB K).prod B, (D.overwriteBase K, b)⟩
  have rows := D.laws_with_constraints K (D.alignment_of_laws K a x.val ha) L b B
  have hx : E.Solvable x.val := ⟨a, (rows a x.val).mp ⟨ha, he⟩⟩
  refine Iff.trans ?_ (E.numerical_kernel (translate N v₀) O hx)
  apply Iff.of_eq
  apply congrArg (Selects (fun y : {v : P | v - v₀ ∈ N} => O y.val))
  funext y z
  apply propext
  cases z with
  | none => exact not_congr (exists_congr fun a => rows a y.val)
  | some a => exact rows a y.val

/-- Supplement to Theorem 21.28. A fixed choice admitting a physical
solution uses its own recalculated operator on the entire translate.
The same laws also force agreement of the chosen linear parts. -/
theorem overwrite_chosen_kernel (M : ↥K → A ≃ₗ[R] A)
    (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, (D.chooseSlopes K M).Laws K a x.val) :
    let G := D.chooseSlopes K M
    (∀ f, linearPart G.M (W.left f) = linearPart G.M (W.right f)) ∧
      (Selects (fun x : {v : P | v - v₀ ∈ N} => O x.val)
        (fun x => (G.overwriteSystem K).Valid x.val) ↔ N ⊓ O.ker ≤ (G.overwriteB K).ker) := by
  intro G
  refine ⟨?_, G.overwrite_kernel K N v₀ sol O⟩
  obtain ⟨x, a, ha⟩ := sol
  exact ((D.chooseSlopes_iff K M a x.val).mp ha).1

/-- Last paragraph of Theorem 21.28. With the linear parts in the
answer, each fiber is either entirely infeasible or has one aligned
choice whose substitution is valid at its representative and whose
recalculated input operator kills the hidden displacements. -/
theorem overwrite_selects_slopes_iff :
    Selects (fun x : {v : P | v - v₀ ∈ N} => O x.val)
      (fun x (z : Option ((↥K → A ≃ₗ[R] A) × (↥K → A))) =>
        z.elim (¬ ∃ M a, (D.chooseSlopes K M).Laws K a x.val)
          (fun p => (D.chooseSlopes K p.1).Laws K p.2 x.val)) ↔
      ∀ x : {v : P | v - v₀ ∈ N},
        (∀ y : {v : P | v - v₀ ∈ N}, O x.val = O y.val →
          ¬ ∃ M a, (D.chooseSlopes K M).Laws K a y.val) ∨
        ∃ M a, let G := D.chooseSlopes K M
          (∀ f, linearPart G.M (W.left f) = linearPart G.M (W.right f)) ∧
          G.overwriteD K a = G.overwriteBase K + G.overwriteB K x.val ∧
          N ⊓ O.ker ≤ (G.overwriteB K).ker := by
  rw [selects_iff_common]
  apply forall_congr'
  intro x
  constructor
  · rintro ⟨_ | ⟨M, a⟩, h⟩
    · exact .inl h
    · obtain ⟨hx, ker⟩ := ((D.chooseSlopes K M).overwrite_fiber_iff K N v₀ O x a).mp h
      obtain ⟨align, eq⟩ := (D.chooseSlopes_iff K M a x.val).mp hx
      exact .inr ⟨M, a, align, eq, ker⟩
  · rintro (bad | ⟨M, a, align, eq, ker⟩)
    · exact ⟨none, bad⟩
    · exact ⟨some (M, a), ((D.chooseSlopes K M).overwrite_fiber_iff K N v₀ O x a).mpr
        ⟨(D.chooseSlopes_iff K M a x.val).mpr ⟨align, eq⟩, ker⟩⟩

end SHIGURE.Ariadne.Network.Primitives
