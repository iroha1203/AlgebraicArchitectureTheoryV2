import Formal.SHIGURE.Part4.DeformationsObstructions.ThickOperation
import Formal.SHIGURE.Part4.Ariadne.CellDiagramData
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Linear data on the actual cells of Chapter 11

## Implementation notes

The field example in Chapter 11 uses a single affine space. Here
the vertex modules may differ and the scalars need not form a field.
Use the original quiver paths to keep the order and labels of the
cells. Both the scaled affine operations and the coefficient complex
use the same recursion, with the tensor orders of ThickData.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]

/-- The vertex modules and the chosen linear parts, before any face equation. -/
structure Core (k : Type u) [CommRing k] (V : Type w) [Quiver.{t} V] where
  /-- Each vertex has its own coefficient module. -/
  A : V → ModuleCat.{v} k
  /-- The core of each named edge, including parallel edges. -/
  ρ : ∀ e : Edge V, A e.1 ≃ₗ[k] A e.2.1

namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}

/-- Coefficients for computing the relative complex with a specified module. -/
abbrev tensor (N : Type*) [AddCommGroup N] [Module k N] : Core k V where
  A x := ModuleCat.of k (P.A x ⊗[k] N)
  ρ e := (P.ρ e).rTensor N

/-- The fixed linear data after extension of scalars to a test algebra. -/
abbrev extend (T : Type u) [CommRing T] [Algebra k T] : Core T V where
  A x := ModuleCat.of T (T ⊗[k] P.A x)
  ρ e := (P.ρ e).baseChange k T _ _

/-- The linear transport in the direction of travel. -/
def carry {x : V} : ∀ {y : V}, Path x y → (P.A x ≃ₗ[k] P.A y)
  | _, .nil => LinearEquiv.refl _ _
  | _, .cons a b => (carry a).trans (P.ρ ⟨_,_,b⟩)

/-- The edge translations in the modules at their targets. -/
abbrev Values := ∀ e : Edge V, P.A e.2.1

/-- Add each edge value after transporting the preceding sum. -/
def accumulate (b : P.Values) {x : V} : ∀ {y : V}, Path x y → P.A y
  | _, .nil => 0
  | _, .cons a e => P.ρ ⟨_,_,e⟩ (accumulate b a) + b ⟨_,_,e⟩

end Core

end SHIGURE.AffineReduction
