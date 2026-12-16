import Formal.SHIGURE.Part4.Ariadne.ChangeDifferential
import Formal.SHIGURE.Part4.Ariadne.ScopeNative

/-! # The scoped complex under the change of reference in Theorem 11.5

## Implementation notes

The vertex subgroup in (11.4) depends on the ambient differential.
We compare its two descriptions inside the same vertex product, then
compare the restricted maps on representatives with equal values.
This keeps transport across the subgroup equality local to `Four.bundle`.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t i j m n

/-- Congruence for `Four.bundle` when the first term is a subgroup as
in (11.4). The first maps must agree on equal ambient representatives. -/
private theorem bundle_congr {A : Type u} {B : Type v} {C : Type w} {D : Type t}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {P Q : AddSubgroup A} (hPQ : P = Q)
    (f : P →+ B) (f' : Q →+ B) (g g' : B →+ C) (h h' : C →+ D)
    (fg : ∀ b, g (f b) = 0) (gh : ∀ c, h (g c) = 0)
    (fg' : ∀ b, g' (f' b) = 0) (gh' : ∀ c, h' (g' c) = 0)
    (hf : ∀ (b : P) (c : Q), b.val = c.val → f b = f' c)
    (hg : g = g') (hh : h = h') :
    Four.bundle f g h fg gh = Four.bundle f' g' h' fg' gh' := by
  subst Q
  have ef : f = f' := AddMonoidHom.ext fun b => hf b b rfl
  subst f' g' h'
  rfl

namespace Layout
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells V}
  (L : Layout K) {R : Selection p q X}

/-- The inverse image defining `Layout.C0` in (11.4) is unchanged
because the vertex differential agrees on every vertex assignment. -/
theorem rebase_C0 (a : R.C1) (S : Set L.Candidate) :
    L.C0 (R.rebase a) S = L.C0 R S := by
  have e : (R.rebase a).d0 = R.d0 := AddMonoidHom.ext (R.rebase_d0 a)
  exact congrArg (fun f : R.C0 →+ R.C1 => L.P.rel0 R ⊓ (L.C1 R S).comap f) e

/-- Theorem 11.5 preserves the full cochain complex of (11.4) for
every permission set, even for a shift supported on forbidden edges. -/
theorem rebase_scopedComplex (H : Frame K R) (a : R.C1) (S : Set L.Candidate) :
    L.scopedComplex (H.rebase a) S = L.scopedComplex H S := by
  refine bundle_congr (L.rebase_C0 (R := R) a S)
    (L.d0 (R.rebase a) S) (L.d0 R S) (L.d1 (R.rebase a) S) (L.d1 R S)
    (L.d2 (R.rebase a)) (L.d2 R)
    (L.d1_d0 S (H.rebase a)) (L.d2_d1 S (H.rebase a))
    (L.d1_d0 S H) (L.d2_d1 S H) ?_ ?_ ?_
  · intro b c e
    exact Subtype.ext ((R.rebase_d0 a b.val).trans (congrArg R.d0 e))
  · exact AddMonoidHom.ext fun h => Subtype.ext (R.rebase_d1 a K h.val)
  · exact AddMonoidHom.ext fun c => Subtype.ext (R.rebase_d2 a K c.val)

end Layout
end SHIGURE.Ariadne
