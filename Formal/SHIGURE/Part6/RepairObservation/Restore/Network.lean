import Formal.SHIGURE.Part6.RepairObservation.Restore.Columns
import Formal.SHIGURE.Part6.RepairObservation.Restore.Primitive
import Formal.SHIGURE.Part6.RepairObservation.Restore.Tables

/-! # Full tables of the actual repaired affine network

Proposition 21.9(4), the optional final step.

## Implementation notes

An operation in the affine tower is an affine equivalence. Tabulate
its translation and every linear column by the uniform reader for
finite coordinates. The primitive implementation only asks for the
base evaluator and the decoded translations. Equality of the resulting
tables even recovers equality of the complete repair objects.
-/

namespace SHIGURE.Ariadne.Network
open Quiver AffineTower CategoryTheory
universe w t

variable {k : Type*} [Field k] {V : Type w} [Quiver.{t} V] {m N : ℕ}
  (order : Fin N ≃ Edge V)

local notation "U" => Fin m → k

/-- The finite table of an operation family in the affine tower. -/
def operationColumns (op : Operations (fun _ : V => point k (U))) :
    List (List (List k)) :=
  Operations.writeTable (X := fun _ : V => point k (U)) order (fun _ => m + 1)
    (fun _ f => affineColumns (show (U) ≃ᵃ[k] (U) from f)) op

/-- All entries together distinguish arbitrary affine operation families. -/
theorem operationColumns_injective :
    Function.Injective (operationColumns (k := k) (m := m) order) :=
  Operations.writeTable_injective (X := fun _ : V => point k (U)) order (fun _ => m + 1)
    (fun _ f => affineColumns (show (U) ≃ᵃ[k] (U) from f))
    (fun _ => affineColumns_injective)

/-- If each operation acts by the computed translation after the
reference, printing it requires just the translation and base evaluator. -/
theorem operationColumns_eq (op : Operations (fun _ : V => point k (U)))
    (h : Edge V → U) (base : Edge V → (U) → U)
    (apply : ∀ e a, (show (U) ≃ᵃ[k] (U) from op e) a = h e + base e a) :
    operationColumns order op = affineTable order h base := by
  have same (e : Edge V) :
      (⇑(show (U) ≃ᵃ[k] (U) from op e)) = fun a => h e + base e a :=
    funext (apply e)
  unfold operationColumns
  apply List.ext_get
  · rw [Operations.writeTable_length, affineTable_length]
  intro i hi _
  have bound : i < N := by rwa [Operations.writeTable_length] at hi
  let j : Fin N := ⟨i, bound⟩
  exact (Operations.writeTable_get (X := fun _ : V => point k (U)) order (fun _ => m + 1)
    (fun _ f => affineColumns (show (U) ≃ᵃ[k] (U) from f)) op j).trans
      ((congrArg List.ofFn (congrArg affineColumns (same (order j)))).trans
        (affineTable_get order h base j).symm)

end SHIGURE.Ariadne.Network

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower CategoryTheory Freeze Space
universe u p w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {m N : ℕ}
  {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  (order : Fin N ≃ Edge V) (D : Primitives k P (Fin m → k) K)
  (L : Edge V → (Fin m → k) ≃ᵃ[k] (Fin m → k)) (B : Layout K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
  (fixed : ∀ f ∈ B.P.faces, D.delta 0 f = 0)
  (pasted : tripleMap D.M K D.c₀ = 0)
  (S : Set B.Candidate) {l d g : ℕ}
  (a : D.input B.P ≃ₗ[k] (Fin l → k))
  (b : edges B (R := selection L (D.ref 0)) k S ≃ₗ[k] (Fin d → k))
  (c : G2 k B.P (selection L (D.ref 0)) ≃ₗ[k] (Fin g → k))

local notation "𝓕" => D.family L B.P align
local notation "𝓒" => D.coefficient L B.P
local notation "hρ" => D.lin L B.P align
local notation "h₀" => D.family_fixed L B.P align fixed pasted
local notation "hδ" => D.affine L B.P align
local notation "restore" => InputFamily.repairOfCoordinates (𝓕) B k hρ
  (D.same L B.P align) 𝓒 h₀ hδ S a b c

variable (v : D.input B.P)

/-- Proposition 21.9(4). With the actual primitives available, successive
finite lists give every entry of the actual restored arrows. -/
theorem repairOfCoordinates_table (x) :
    operationColumns order (restore v x).op =
      affineTable order (D.decodedTranslations L B S b x.val) (D.edge v.val) :=
  operationColumns_eq order _ _ _ (D.repairOfCoordinates_apply L B align fixed pasted S a b c v x)

/-- The table computed from the original base evaluations identifies
the actual repair uniquely, including its lifts in the original tower. -/
theorem repairOfCoordinates_table_iff (x) (R : Repair (D.actual L align v.val) B S) :
    restore v x = R ↔
      affineTable order (D.decodedTranslations L B S b x.val) (D.edge v.val) =
        operationColumns order R.op := by
  rw [← D.repairOfCoordinates_table order L B align fixed pasted S a b c v x,
    (operationColumns_injective order).eq_iff]
  exact ⟨congrArg Repair.op, Repair.ext⟩

end SHIGURE.Ariadne.Network.Primitives
