import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicRelation

/-! # Full local solution fibers of Theorem 11.12

## Implementation notes

Undoing the support split of (11.9) gives the domain of `localFiber` for
every right hand side. Translating by a chosen solution would exclude
empty fibers. Only the comparison of public values uses nonsharing.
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

/-- Reassemble both supports in (11.9) for any relative target, using
the same linearity and fixed frame data as the actual blocks. -/
def targetUnsplit (k : Type o) [Field k] [∀ x, Module k (R.A x)]
    (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
    (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (hf : L.P.Fixed H)
    (r : LocalKernel.C2 L.P U R) :
    Fiber.Solution (retarget (Blocks.actual k lin L O U H hf) r) ≃
      {a // LocalKernel.d1 L.P U R a = r} where
  toFun b := ⟨(split k L O U R).symm b.val,
    (Blocks.actual_equation k lin L O U H hf b.val.1 b.val.2).symm.trans b.property⟩
  invFun a := ⟨split k L O U R a.val, by
    have eq := Blocks.actual_equation k lin L O U H hf
      (split k L O U R a.val).1 (split k L O U R a.val).2
    rw [Prod.mk.eta, LinearEquiv.symm_apply_apply] at eq
    exact eq.trans a.property⟩
  left_inv b := Subtype.ext ((split k L O U R).apply_symm_apply b.val)
  right_inv a := Subtype.ext ((split k L O U R).symm_apply_apply a.val)

variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (H : Frame K R) (hf : L.P.Fixed H) (r : LocalKernel.C2 L.P U R)

local notation "oldSystem" => retarget (Blocks.actual k lin L O U H hf) r
local notation "newSystem" => retarget (Blocks.actual k (F.linear k lin) (layout e L)
  (project e ⁻¹' O) (part e U) (F.frame H) (Iff.mpr (F.fixed_iff H L.P) hf)) (AddEquiv.symm (F.localFaces L U) r)

/-- Theorem 11.12 on the two blocks before elimination. An always
allowed edge contributes its first segment precisely where present. -/
def targetSolutions :
    Fiber.Solution newSystem ≃ Fiber.Solution oldSystem × F.parameter U :=
  (targetUnsplit k (F.linear k lin) (layout e L) (project e ⁻¹' O) (part e U)
    (F.frame H) (Iff.mpr (F.fixed_iff H L.P) hf) (AddEquiv.symm (F.localFaces L U) r)).trans
    ((F.localFiber L h U r).trans
      ((targetUnsplit k lin L O U H hf r).symm.prodCongr (Equiv.refl _)))

/-- For an unshared edge the solution comparison of Theorem 11.12
induces the given public identification for every target. -/
theorem target_solutions_public (b : Fiber.Solution newSystem) :
    F.publicLine k L h O U out b.val.2 =
      (F.targetSolutions k L h O U lin H hf r b).1.val.2 := by
  let Q := split k (layout e L) (project e ⁻¹' O) (part e U) F.selection
  have hz := congrArg Prod.snd (Q.apply_symm_apply b.val)
  exact (congrArg (F.publicLine k L h O U out) hz).symm.trans
    (F.public_fold k L h O U out (Q.symm b.val))

end Factor

end SHIGURE.Ariadne.Subdivision
