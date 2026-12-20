import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! # Regular matrix families of Setting 21.11

## Implementation notes

For a scope and a query set the five coordinate types index the known
equations, inputs, defects, allowed corrections and queried values. The
summands in (21.10) retain these original indices, which can have distinct
universes. The block constructions commute with every ring homomorphism.
This also supplies their interpretation at an arbitrary scheme point.
-/

namespace SHIGURE.RepairCharts

open Matrix

/-- The regular coefficients of (21.9) for a specified scope and query set.
The types H and J already contain just the selected coordinates. -/
@[ext]
structure Equations (R : Type*) (I : Type*) (N : Type*) (P : Type*) (H : Type*) (J : Type*) where
  /-- The known equations, including the fixed declarations. -/
  L : Matrix I N R
  /-- The specified value of the known equations. -/
  s : I → R
  /-- Input coefficient of the right hand side of the repair equation. -/
  B : Matrix P N R
  /-- Constant right hand side of the repair equation. -/
  b : P → R
  /-- The restriction of the differential to the allowed coordinates. -/
  D : Matrix P H R
  /-- The selected queries after removing their constants. -/
  O : Matrix J N R

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} {T : Type*}

/-- The matrix augmented on the right by one column as in Theorem 21.12. -/
def augment (A : Matrix I N R) (c : I → R) : Matrix I (N ⊕ Unit) R :=
  fromCols A (replicateCol Unit c)

/-- Specialization of the augmented system keeps its right hand side. -/
theorem map_augment (A : Matrix I N R) (c : I → R) (f : R → T) :
    (augment A c).map f = augment (A.map f) (f ∘ c) := by
  ext i (j | j) <;> rfl

namespace Equations

variable (E : Equations R I N P H J)

/-- Equation (21.10), the joint known and observed linear map. -/
def Q : Matrix (I ⊕ J) N R := fromRows E.L E.O

/-- Equation (21.10), the right hand side of the joint input and repair test. -/
def c : I ⊕ P → R := Sum.elim E.s E.b

variable [CommRing R] [CommRing T]

/-- Equation (21.10), simultaneous search for an input and its correction. -/
def M : Matrix (I ⊕ P) (N ⊕ H) R := fromBlocks E.L 0 (-E.B) E.D

/-- Equation (21.10), the block matrix testing the decision condition. -/
def K : Matrix (P ⊕ (I ⊕ J)) (H ⊕ N) R := fromBlocks E.D E.B 0 E.Q

/-- The coefficient change on all six entries of (21.9). -/
def map (φ : R →+* T) : Equations T I N P H J :=
  ⟨E.L.map φ, φ ∘ E.s, E.B.map φ, φ ∘ E.b, E.D.map φ, E.O.map φ⟩

/-- Evaluation at the residue field of the indicated point of Spec R. -/
noncomputable def atPoint (t : PrimeSpectrum R) : Equations t.asIdeal.ResidueField I N P H J :=
  E.map (algebraMap R t.asIdeal.ResidueField)

/-- Successive changes of coefficients are the single composite change. -/
theorem map_map {S : Type*} [CommRing S] (φ : R →+* T) (ψ : T →+* S) :
    (E.map φ).map ψ = E.map (ψ.comp φ) := rfl

/-- The joint observation matrix specializes before or after assembling its rows. -/
theorem map_Q (φ : R →+* T) : E.Q.map φ = (E.map φ).Q := fromRows_map _ _ _

/-- The joint right hand side specializes coordinate by coordinate. -/
theorem map_c (φ : R →+* T) : φ ∘ E.c = (E.map φ).c := by
  funext i
  cases i <;> rfl

/-- The simultaneous input and correction matrix is regular in the coefficients. -/
theorem map_M (φ : R →+* T) : E.M.map φ = (E.map φ).M := by
  ext (i | i) (j | j) <;> simp [M, map]

/-- The decision matrix is regular in the coefficients. -/
theorem map_K (φ : R →+* T) : E.K.map φ = (E.map φ).K := by
  rw [K, K, fromBlocks_map, map_Q]
  simp [map]

/-- A solution of the regular system remains a solution under every
coefficient change, including passage to any residue field. -/
theorem map_solution [Fintype N] [Fintype H] (φ : R →+* T)
    (v : N → R) (h : H → R) (hv : E.L *ᵥ v = E.s) (hh : E.D *ᵥ h = E.b + E.B *ᵥ v) :
    (E.map φ).L *ᵥ (φ ∘ v) = (E.map φ).s ∧
      (E.map φ).D *ᵥ (φ ∘ h) = (E.map φ).b + (E.map φ).B *ᵥ (φ ∘ v) := by
  constructor
  · funext i
    exact (φ.map_mulVec E.L v i).symm.trans (congrArg φ (congrFun hv i))
  · funext i
    change (E.D.map φ *ᵥ (φ ∘ h)) i = φ (E.b i) + (E.B.map φ *ᵥ (φ ∘ v)) i
    rw [← φ.map_mulVec, ← φ.map_mulVec, hh, Pi.add_apply, map_add]

end Equations

end SHIGURE.RepairCharts
