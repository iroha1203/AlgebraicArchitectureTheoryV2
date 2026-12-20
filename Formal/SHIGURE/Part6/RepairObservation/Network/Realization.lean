import Formal.SHIGURE.Part6.RepairObservation.Network.Recovery

/-! # Comparing the two solution groupoids of Proposition 21.2

## Implementation notes

The given point maps are exact inverses. The equality transports in the
proof of the functor identities contribute zero labels, so these particular
functors give the equivalence, including their effects on parallel arrows.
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
  (S : Set L.Candidate) (v : P)
open Freeze EquationAction
local notation "η" => F.solutionsEquiv L k lin same C fixed aff S v
local notation "Ω" => F.Solutions L k lin C fixed aff S v
local notation "N" => F.native L k lin same C fixed aff S v
local notation "J" => F.readNative L k lin same C fixed aff S v

/-- Reading a solution after writing it changes no object or arrow. -/
theorem native_read : N ⋙ J = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => (η).symm_apply_apply x) ?_
  intro x y f
  apply hom_ext
  rw [label_comp, label_comp, label_eqToHom, label_eqToHom, zero_add, add_zero]
  apply Subtype.ext
  funext w
  rfl

/-- Writing a native solution back gives its original vertex cochain
even for a nontrivial automorphism. -/
theorem read_native : J ⋙ N = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => (η).apply_symm_apply x) ?_
  intro x y f
  apply Translation.ext
  rw [Translation.comp_b, Translation.comp_b, Translation.eqToHom_b,
    Translation.eqToHom_b, zero_add, add_zero]
  apply Subtype.ext
  funext w
  rfl

/-- Proposition 21.2 at the level of the two actions, using the actual
linear equation in the domain and the original cochains in the target. -/
def nativeEquivalence : Ω ≌ Solution (F.frame v) L S :=
  CategoryTheory.Equivalence.mk N J
    (eqToIso (F.native_read L k lin same C fixed aff S v).symm)
    (eqToIso (F.read_native L k lin same C fixed aff S v))

end SHIGURE.Ariadne.InputFamily
