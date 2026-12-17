import Formal.SHIGURE.Part4.Ariadne.ReplacementExistAffine
import Formal.SHIGURE.Part4.Ariadne.PinContextRestrict

/-! # The affine overlap in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,r,s} V} {D : Layout K}
  {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  {R : Edge V → (A ≃ᵃ[k] A)} {c : K.F → A} {S : Set D.Candidate}
  {Y : Type i} [Quiver.{j} Y] {T : Cells Y} {M : Layout T}
  {Q : Edge Y → (A ≃ᵃ[k] A)} {d : T.F → A}
  {U W : Closed T} {σ : Set M.Candidate}

/-- Primitive names of the shared presentation. The image covers all shared
edges, including fixed and always permitted ones. Every common Law belongs
to the intersection, and shared candidates have the same permission. -/
structure Common (D : Layout K) (R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A)
    (S : Set D.Candidate) (M : Layout T) (Q : Edge Y → (A ≃ᵃ[k] A)) (d : T.F → A)
    (σ : Set M.Candidate) (U W : Closed T) extends Pin.Region D R c M Q d where
  /-- All shared edge names and no private ones. -/
  edges : Set.range (Pin.link map) = (U.inter W).edges
  /-- The shared comparison is enforced on the overlap. -/
  faces : ∀ f, face f ∈ (U.inter W).faces
  /-- Identical permissions on common candidates. -/
  permissions : ∀ e : D.Candidate, Pin.candidateName D R c M Q d toRegion e ∈ σ ↔ e ∈ S

variable (C : Common D R c S M Q d σ U W)
  (P : Edge Y → (A ≃ᵃ[k] A))
  (a : ∀ f, (word Q (T.left f)).linear = (word Q (T.right f)).linear)
local notation "H" => frame P Q T d a
local notation "J" => U.inter W

/-- Read the actual displacement of the operation at zero. -/
def vector (x : LocalRepair H M.P J) (e : Edge V) : A :=
  let b := Pin.link C.map e
  (show A ≃ᵃ[k] A from x.op b) 0 - Q b 0

/-- Each shared edge reads the difference of the two operations at zero. -/
theorem vector_apply (x : LocalRepair H M.P J) (e : Edge V) :
    vector C P a x e =
      (show A ≃ᵃ[k] A from x.op (Pin.link C.map e)) 0 - Q (Pin.link C.map e) 0 := rfl

/-- Recover a local affine operation from its displacement. -/
theorem local_shift (x : LocalRepair H M.P J) (b : Edge Y) :
    (show A ≃ᵃ[k] A from x.op b) =
      shift k ((show A ≃ᵃ[k] A from x.op b) 0 - Q b 0) * Q b := by
  apply AffineEquiv.ext
  intro z
  change (show A ≃ᵃ[k] A from x.op b) z =
    (show A ≃ᵃ[k] A from x.op b) 0 - Q b 0 + Q b z
  rw [← x.adjusted_coord, adjusted_apply, adjusted_apply, map_zero (Q b).linear,
    zero_add,add_comm (Q b 0),add_sub_cancel_right,← evaluate,add_comm]

end SHIGURE.Ariadne.Replacement
