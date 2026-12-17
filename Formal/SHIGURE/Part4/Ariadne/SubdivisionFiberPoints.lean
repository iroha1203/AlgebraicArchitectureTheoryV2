import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberSolutions
import Formal.SHIGURE.Part4.Ariadne.FiberCoordinate

/-! # Generated local objects and recovery in Theorem 11.12

## Implementation notes

The two sections in (11.9) may lift the same residual differently.
Comparing the recovered solutions accounts for that change of lift.
Transporting only the kernel vector would require compatible sections.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}

namespace Factor
open Partition
universe o
/-- The section input to (11.9), indexed by the entire block system. -/
abbrev sectionOf {k : Type o} [Field k] {G : Type u} {Z : Type v} {M : Type w} {B : Type t}
    [AddCommGroup G] [Module k G] [AddCommGroup Z] [Module k Z]
    [AddCommGroup M] [Module k M] [AddCommGroup B] [Module k B]
    (S : Blocks.System k G Z M B) := Blocks.Section S.D

variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (H : Frame K R) (hf : L.P.Fixed H) (r : LocalKernel.C2 L.P U R)

local notation "oldSystem" => retarget (Blocks.actual k lin L O U H hf) r
local notation "newSystem" => retarget (Blocks.actual k (F.linear k lin) (layout e L)
  (project e ⁻¹' O) (part e U) (F.frame H) (Iff.mpr (F.fixed_iff H L.P) hf)) (AddEquiv.symm (F.localFaces L U) r)
variable (sOld : sectionOf (retarget (Blocks.actual k lin L O U H hf) r))
    (sNew : sectionOf (retarget (Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
      (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf)) ((F.localFaces L U).symm r)))

/-- Theorem 11.12 on all generated objects of (11.9), with independently
chosen linear sections on the original and subdivided pieces. -/
def targetPoints : Fiber.Point newSystem ≃ Fiber.Point oldSystem × F.parameter U :=
  (Fiber.equivalence newSystem sNew).trans
    ((F.targetSolutions k L h O U lin H hf r).trans
      ((Fiber.equivalence oldSystem sOld).symm.prodCongr (Equiv.refl _)))

/-- The public component of `targetPoints` is independent of both
sections whenever the subdivided edge is outside the shared set. -/
theorem target_points_public (a : Fiber.Point newSystem) :
    F.publicLine k L h O U out a.1.val =
      (F.targetPoints k L h O U lin H hf r sOld sNew a).1.1.val :=
  F.target_solutions_public k L h O U out lin H hf r (Fiber.recov newSystem sNew a)

local notation "oldSplit" => split k L O U R
local notation "newSplit" => split k (layout e L) (project e ⁻¹' O) (part e U) F.selection

/-- Under `targetPoints`, recovery in (11.9) returns both the folded
correction and the value on the first segment of the split edge. -/
theorem target_points_recov (a : Fiber.Point newSystem) :
    ((oldSplit).symm (Fiber.recov oldSystem sOld
        (F.targetPoints k L h O U lin H hf r sOld sNew a).1).val,
      (F.targetPoints k L h O U lin H hf r sOld sNew a).2) =
    (F.foldLocal L h U ((newSplit).symm (Fiber.recov newSystem sNew a).val),
      F.firstLocal L U ((newSplit).symm (Fiber.recov newSystem sNew a).val)) := by
  let b := F.targetSolutions k L h O U lin H hf r (Fiber.recov newSystem sNew a)
  refine Prod.ext ?_ rfl
  have eq := congrArg (fun z : Fiber.Solution oldSystem => (oldSplit).symm z.val)
    (Fiber.recov_coord oldSystem sOld b.1)
  exact eq.trans ((oldSplit).symm_apply_apply
    (F.foldLocal L h U ((newSplit).symm (Fiber.recov newSystem sNew a).val)))

/-- Conversely, every old point and every admissible parameter
recover the expanded correction of Theorem 11.12. -/
theorem target_points_restore (a : Fiber.Point oldSystem) (b : F.parameter U) :
    (newSplit).symm (Fiber.recov newSystem sNew
      ((F.targetPoints k L h O U lin H hf r sOld sNew).symm (a,b))).val =
    F.unfoldLocal L h U ((oldSplit).symm (Fiber.recov oldSystem sOld a).val) b := by
  apply (F.localEdges L h U).injective
  have eq := F.target_points_recov k L h O U lin H hf r sOld sNew
    ((F.targetPoints k L h O U lin H hf r sOld sNew).symm (a,b))
  rw [Equiv.apply_symm_apply] at eq
  exact eq.symm.trans (F.fold_unfold L h U
    ((oldSplit).symm (Fiber.recov oldSystem sOld a).val) b).symm

end Factor

end SHIGURE.Ariadne.Subdivision
