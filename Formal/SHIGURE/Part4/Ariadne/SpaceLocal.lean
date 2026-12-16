import Formal.SHIGURE.Part4.Ariadne.SpaceTerms

/-! # Relative linear differentials on a closed piece in Theorem 11.7

## Implementation notes

The first step of Theorem 11.7 uses the local equation and the vertex
action on the same relative cochains. Retaining the additive maps of
`LocalKernel` keeps their fixed coordinates and lets us use the complex
identities of Lemma 11.3 directly. Passing to matrices here would require
choosing bases before decomposing the edge space.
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
  (P U : Closed K)

/-- The vertex action before splitting the local edge space in Theorem 11.7. -/
def d0 : C0 k P U R →ₗ[k] C1 k P U R :=
  { LocalKernel.d0 P U R with
    map_smul' := by
      intro r b
      apply Subtype.ext
      exact map_smul (Scalar.localVertex k lin U) r b.val }

/-- Evaluate `d0` as the displacement in the original local action. -/
theorem d0_apply (b : C0 k P U R) : d0 k lin P U b = LocalKernel.d0 P U R b := rfl

/-- The linear part of the local equation used to form the relation in (11.9). -/
def d1 : C1 k P U R →ₗ[k] C2 k P U R :=
  { LocalKernel.d1 P U R with
    map_smul' := by
      intro r a
      apply Subtype.ext
      exact map_smul (Scalar.localEdge k lin U) r a.val }

/-- Evaluate `d1` on the actual correction in the relative face equation. -/
theorem d1_apply (a : C1 k P U R) : d1 k lin P U a = LocalKernel.d1 P U R a := rfl

/-- The linear constraints on relative faces given by the retained scripts. -/
def d2 : C2 k P U R →ₗ[k] C3 k P U R :=
  { LocalKernel.d2 P U R with
    map_smul' := by
      intro r c
      apply Subtype.ext
      exact map_smul (Scalar.localFace k lin U) r c.val }

/-- Evaluate `d2` by the same signed sums as the local additive complex. -/
theorem d2_apply (c : C2 k P U R) : d2 k lin P U c = LocalKernel.d2 P U R c := rfl

variable (H : Frame K R)

include H in
/-- The frame identities give the relation used in (11.10) before splitting edges. -/
theorem d1_d0 (b : C0 k P U R) : d1 k lin P U (d0 k lin P U b) = 0 :=
  LocalKernel.d1_d0 P U H b

include H in
/-- The same frame makes the local face constraints vanish on every correction image. -/
theorem d2_d1 (a : C1 k P U R) : d2 k lin P U (d1 k lin P U a) = 0 :=
  LocalKernel.d2_d1 P U H a

end SHIGURE.Ariadne.Space
