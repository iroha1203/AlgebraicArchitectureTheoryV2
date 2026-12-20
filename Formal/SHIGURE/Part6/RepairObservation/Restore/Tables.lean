import Formal.SHIGURE.Part6.RepairObservation.Restore.Result
import Mathlib.Data.List.OfFn

/-! # Writing complete tables of the restored operations

Proposition 21.9(4). The operation family can be applied before any
request to print all its coordinates.

## Implementation notes

Enumerate the edges and the coordinates for each edge only at the time
of tabulation. Different edges may use different finite representations.
A separate injectivity result states when reading the table back
determines the whole operation. The affine instance supplies such
readings by evaluation, without listing every point of the state space.
-/

namespace SHIGURE.Ariadne.Operations
open CategoryTheory Quiver
universe u v w t

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {X : V → E} {Z : Type*} {N : ℕ} (order : Fin N ≃ Edge V) (width : Edge V → ℕ)
  (read : ∀ e : Edge V, (X e.1 ⟶ X e.2.1) → Fin (width e) → Z) (op : Operations X)

/-- Write all edge coordinates from the given operations and supplied
coordinate readers. Both loops have explicit finite bounds. -/
def writeTable : List (List Z) :=
  List.ofFn fun i => List.ofFn (read (order i) (op (order i)))

/-- There is precisely one row per named edge, including parallel ones. -/
theorem writeTable_length : (writeTable order width read op).length = N :=
  List.length_ofFn

/-- Each row contains all coordinates of the selected edge, in order. -/
theorem writeTable_get (i : Fin N) :
    (writeTable order width read op).get
      ⟨i.val, by rw [writeTable_length]; exact i.isLt⟩ =
      List.ofFn (read (order i) (op (order i))) := by
  unfold writeTable
  rw [List.get_ofFn]
  rfl

/-- Complete coordinates determine all operations. No decidable equality
on operations is needed to perform or to justify the computation. -/
theorem writeTable_injective (complete : ∀ e, Function.Injective (read e)) :
    Function.Injective (writeTable order width read) := by
  intro f g h
  funext e
  obtain ⟨i, rfl⟩ := order.surjective e
  apply complete (order i)
  exact List.ofFn_injective (congrFun (List.ofFn_injective h) i)

end SHIGURE.Ariadne.Operations

namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver Freeze Space
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) {l d g : ℕ}
  (a : P ≃ₗ[k] (Fin l → k))
  (b : (edges L (R := F.op 0) k S) ≃ₗ[k] (Fin d → k))
  (c : (G2 k L.P (F.op 0)) ≃ₗ[k] (Fin g → k))

local notation "A" => F.correctionProblem L k lin C fixed aff S
local notation "M" => Correction.inCoordinates (A) a b c
open Operations

local notation "restore" => F.repairOfCoordinates L k lin same C fixed aff S a b c
local notation "output" => F.restoreOutput L k lin same C fixed aff S a b c

variable {Z : Type*} {N : ℕ} (order : Fin N ≃ Edge V) (width : Edge V → ℕ)
  (read : ∀ e : Edge V, (X e.1 ⟶ X e.2.1) → Fin (width e) → Z)

/-- The finite calculation on the base and the numerical answer gives
the exact table of the restored object. Failure produces no table. -/
theorem restoreOutput_table (v : P) (z hz) :
    z.map (fun x => writeTable order width read
      ((F.op 0).applyCoordinates L k S b x (F.op v).base)) =
      (output v z hz).map (fun R => writeTable order width read R.op) := by
  have eq := congrArg (Option.map (writeTable order width read))
    (F.restoreOutput_op L k lin same C fixed aff S a b c v z hz)
  rw [Option.map_map, Option.map_map] at eq
  exact eq.symm

/-- With complete edge coordinates and a common numerical correction,
the tables differ precisely when the actual bases differ. This explains
why the base must be available for the last step of Proposition 21.9. -/
theorem repairOfCoordinates_table_eq_iff (complete : ∀ e, Function.Injective (read e))
    (v w : P) (x : {x // (M).D x = (M).rhs (a v)})
    (hw : (M).D x.val = (M).rhs (a w)) :
    writeTable order width read (restore v x).op =
      writeTable order width read (restore w ⟨x.val, hw⟩).op ↔
      (F.op v).base = (F.op w).base :=
  (writeTable_injective order width read complete).eq_iff.trans
    (F.repairOfCoordinates_op_eq_iff L k lin same C fixed aff S a b c v x w hw)

end SHIGURE.Ariadne.InputFamily
