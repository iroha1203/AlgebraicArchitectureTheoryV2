import Formal.SHIGURE.Part4.Ariadne.SpaceTerms

/-! # Global relative differentials over the field of Theorem 11.7

## Implementation notes

Extend the additive maps of Construction 11.2 on the original kernels
of restriction. The scalar laws follow on ambient values from linear
edge transport. Choosing bases here would obscure the identification
of the resulting cochains with the inputs to the repair equation.
-/

noncomputable section
namespace SHIGURE.Ariadne.Space
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
  (P : Closed K)

/-- The linear translation of edge corrections by relative vertex cochains in (11.3). -/
def globalD0 : G0 k P R →ₗ[k] G1 k P R :=
  { P.rd0 R with
    map_smul' := fun a b => Subtype.ext (Scalar.d0_smul k lin a b.val) }

/-- Evaluate the translation by the original relative reidentification map. -/
theorem globalD0_apply (b : G0 k P R) : globalD0 k lin P b = P.rd0 R b := rfl

/-- The linear part of the global repair equation of Theorem 11.7. -/
def globalD1 : G1 k P R →ₗ[k] G2 k P R :=
  { P.rd1 R with
    map_smul' := fun a h => Subtype.ext (Scalar.d1_smul k lin K a h.val) }

/-- Use the same face values as in the additive repair equation. -/
theorem globalD1_apply (h : G1 k P R) : globalD1 k lin P h = P.rd1 R h := rfl

/-- The linear comparison of the two scripts on each relative three-cell. -/
def globalD2 : G2 k P R →ₗ[k] G3 k P R :=
  { P.rd2 R with
    map_smul' := fun a d => Subtype.ext (Scalar.d2_smul k lin (K := K) a d.val) }

/-- Evaluate the comparison by the relative differential of Construction 11.2. -/
theorem globalD2_apply (d : G2 k P R) : globalD2 k lin P d = P.rd2 R d := rfl

variable (H : Frame K R)

include H in
/-- By Lemma 11.3, translating by a vertex cochain preserves the face equations. -/
theorem globalD1_D0 (b : G0 k P R) : globalD1 k lin P (globalD0 k lin P b) = 0 :=
  P.rd1_rd0 H b

include H in
/-- The script identity of Lemma 11.3 holds on the image of the linear repair map. -/
theorem globalD2_D1 (h : G1 k P R) : globalD2 k lin P (globalD1 k lin P h) = 0 :=
  P.rd2_rd1 H h

end SHIGURE.Ariadne.Space
