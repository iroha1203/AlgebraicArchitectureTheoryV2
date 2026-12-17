import Formal.SHIGURE.Part4.Ariadne.NetworkCountTable
import Formal.SHIGURE.Part4.Ariadne.AffineSplitCompose
import Formal.SHIGURE.Part4.Ariadne.AffineSplitMoves

/-! # Splitting the repeated reflection in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

open Subdivision CategoryTheory

/-- The repeated internal edge. -/
def repeated := loop .a

/-- The first reference map sends t to t+1. -/
def firstOp : F ≃ᵃ[F] F := shift F 1

/-- The second reference map sends t to -t+1. -/
def secondOp : F ≃ᵃ[F] F := shift F 1 * (LinearEquiv.neg F).toAffineEquiv

variable (x y : F)

/-- These actual operations factor the reflection at every input. -/
theorem factors : secondOp * firstOp = ops true x y repeated := by
  apply AffineEquiv.ext
  intro t
  change 1 + -(1+t) = -t
  abel

/-- Both occurrences are eligible for a single subdivision. -/
theorem eligible : repeated ∈ design.always := (always _).mpr (Or.inr rfl)

/-- Use the actual strong decomposition of the affine tower. -/
def division :=
  factor (ops true x y) (ops true x y) repeated firstOp secondOp (factors x y)

/-- The groupoid for each permission set on the subdivided network. -/
abbrev Expanded (S : Set design.Candidate) :=
  Repair ((division x y).frame (diagram true x y)) (layout repeated design)
    (scope repeated design eligible S)

/-- The additional vector is free, also over any fixed old repair. -/
def contract (S : Set design.Candidate) : Expanded x y S ≃ Repairs true x y S × F :=
  splitObjects (ops true x y) (ops true x y) repeated firstOp secondOp (factors x y)
    cells (fun _ => 0) (aligned true x y) design eligible S

/-- Restricting a reidentification is a bijection even when the
two first segments carry different corrections. -/
def contractHom (S : Set design.Candidate) (r s : Expanded x y S) :
    (r ⟶ s) ≃ ((contract x y S r).1 ⟶ (contract x y S s).1) :=
  oldHom (ops true x y) (ops true x y) repeated firstOp secondOp (factors x y)
    cells (fun _ => 0) (aligned true x y) design eligible S r s

end SHIGURE.Ariadne.Network
