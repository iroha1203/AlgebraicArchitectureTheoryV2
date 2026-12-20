import Formal.SHIGURE.Part6.RepairObservation.Network.Transport
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldData
import Formal.SHIGURE.Part4.Ariadne.AdjustmentDefect
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The linear correction equation of Construction 21.1

## Implementation notes

Use the submodules and differentials of Theorem 11.23 on the original
projection kernels. Equality of transports makes the maps at zero apply
throughout the input family. The supplied affine coefficient is only
ambient. The fixed laws put its entire image in the relative face space,
so the restriction of its codomain needs no extra hypothesis.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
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
open Freeze Space

/-- The common edge isomorphism in (21.1) uses the transport (11.1)
and the bijectivity of the original frame. -/
def transport (e : Edge V) : (F.op 0).A e.1 ≃ₗ[k] (F.op 0).A e.2.1 :=
  { (F.frame 0).rhoEquiv e.2.2.toPath with map_smul' := lin e }

omit [Module k P] in
include same in
/-- Every input uses this very same linear transport. -/
theorem transport_apply (v : P) (e : Edge V) (b : (F.op 0).A e.1) :
    F.transport k lin e b = (F.op v).edgeRho e b := (same v e b).symm

include fixed aff in
/-- Every parameter coefficient vanishes on the fixed faces, since it is
the difference between the two actual defects. -/
theorem coefficient_mem (v : P) :
    C v ∈ G2 k L.P (F.op 0) := by
  have hv := (F.mem_faces_iff L v _).mp ((F.fixed_iff L v).mp (fixed v))
  have h₀ := (F.fixed_iff L 0).mp (fixed 0)
  have difference := (L.P.rel2 (F.op 0)).sub_mem hv h₀
  rw [aff v, add_sub_cancel_left] at difference
  exact difference

/-- The constant right hand side in (21.1) is the negative actual
relative defect of the origin. -/
def baseTerm (h : L.P.Fixed (F.frame 0)) : G2 k L.P (F.op 0) :=
  -(L.P.defect (F.frame 0) h)

/-- The input operator in (21.1) is the negative restriction of the
computed or supplied linear coefficient to relative face values. -/
def inputMap : P →ₗ[k] G2 k L.P (F.op 0) :=
  -(C.codRestrict _ (F.coefficient_mem L k C fixed aff))

/-- The affine right hand side in a target space common to all scopes. -/
def rhs (v : P) : G2 k L.P (F.op 0) :=
  F.baseTerm L k (fixed 0) + F.inputMap L k C fixed aff v

/-- Read the relative input operator on ambient face arrays. -/
theorem inputMap_val (v : P) : (F.inputMap L k C fixed aff v).val = -(C v) := rfl

/-- The computed right hand side is exactly the signed defect of this
input, with its original vertex kernels. -/
theorem rhs_val (v : P) :
    (F.rhs L k C fixed aff v).val = -(F.frame v).delta := by
  change -(F.frame 0).delta + -(C v) = -(F.frame v).delta
  rw [aff v, neg_add]

variable (S : Set L.Candidate)

section Cochains
omit [Module k P]

/-- The correction space uses the fixed edges and the names of all
forbidden candidates. All other coordinates are unrestricted. -/
theorem mem_corrections (h : (F.op 0).C1) :
    h ∈ edges L (R := F.op 0) k S ↔
      h ∈ G1 k L.P (F.op 0) ∧ ∀ e : L.Candidate, e ∉ S → h e.val = 0 :=
  L.mem_C1 (F.op 0) S h

/-- The cochain subspace in (21.1) is precisely the one in (11.4).
In particular, the endpoints of a forbidden edge are tested jointly. -/
theorem mem_reidentifications (b : (F.op 0).C0) :
    b ∈ vertices L k lin S ↔
      b ∈ G0 k L.P (F.op 0) ∧ (F.op 0).d0 b ∈ edges L (R := F.op 0) k S :=
  L.mem_C0 (F.op 0) S b

/-- The relative correction map has the specified path-difference coordinates. -/
theorem differential_apply (h : edges L (R := F.op 0) k S) (f : K.F) :
    (edgeD L k lin S h).val f =
      (F.op 0).T h.val (K.left f) - (F.op 0).T h.val (K.right f) := rfl

/-- Lemma 11.3 verifies the identity needed to act on the whole solution
fiber in Proposition 21.2. -/
theorem differential_vertex (b : vertices L k lin S) :
    edgeD L k lin S (vertexD L k lin S b) = 0 :=
  L.d1_d0 S (F.frame 0) b

/-- The canonical map to the quotient by all corrections allowed in the
chosen scope. It is computed from the origin and is common to every input. -/
def projection : G2 k L.P (F.op 0) →ₗ[k]
    (G2 k L.P (F.op 0) ⧸ LinearMap.range (edgeD L k lin S)) :=
  (LinearMap.range (edgeD L k lin S)).mkQ

/-- Only the scoped correction image is killed by the projection in (21.1). -/
theorem projection_ker :
    LinearMap.ker (F.projection L k lin S) = LinearMap.range (edgeD L k lin S) :=
  Submodule.ker_mkQ _

end Cochains

include same in
/-- Construction 21.1. The single linear equation at the origin is
equivalent at each parameter to the native equation of Theorem 11.5. -/
theorem equation_iff (v : P) (h : edges L (R := F.op 0) k S) :
    edgeD L k lin S h = F.rhs L k C fixed aff v ↔
      (F.op v).d1 K h.val = -(F.frame v).delta := by
  rw [Subtype.ext_iff, F.rhs_val, F.edge_eq same v]
  exact Iff.rfl

include same in
/-- Proposition 21.2. Substitution into the actual paths and the given
face comparisons is equivalent to (21.1), in both directions. -/
theorem actual_iff (v : P) (h : edges L (R := F.op 0) k S) :
    (∀ f, Operations.path ((F.op v).adjusted h.val) (K.left f) ≫
      arrow ((F.frame v).compare f) =
      Operations.path ((F.op v).adjusted h.val) (K.right f)) ↔
      edgeD L k lin S h = F.rhs L k C fixed aff v :=
  ((F.frame v).adjusted_iff h.val).trans
    (F.equation_iff L k lin same C fixed aff S v h).symm

end SHIGURE.Ariadne.InputFamily
