import Formal.SHIGURE.Part4.Ariadne.ReplaceData
import Mathlib.CategoryTheory.SingleObj

/-! # A nontrivial comparison over the identity in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Replace
open CategoryTheory Limits
universe u
variable {G : Type u} [CommGroup G]

/-- A shared automorphism on the single-object groupoid. Commutativity
makes the same comparison natural for every internal arrow. -/
def twist (g : G) :
    (CategoryTheory.Equivalence.refl (C := SingleObj G)).functor ⋙ 𝟭 (SingleObj G) ≅
       𝟭 (SingleObj G) :=
  NatIso.ofComponents (fun x => asIso (show x ⟶ x from g))
    (fun f => show g * (f : G) = f * g from mul_comm _ _)

/-- The original gluing is the identity. -/
def base (G : Type u) [CommGroup G] :
    CategoricalPullback (𝟭 (SingleObj G)) (𝟭 (SingleObj G)) :=
  ⟨SingleObj.star G, SingleObj.star G, Iso.refl _⟩

/-- Theorem 11.9. Even for the identity internal equivalence, dropping
the shared comparison changes the result whenever it is nonidentity. -/
theorem twist_test (g : G) :
    ((forward (CategoryTheory.Equivalence.refl (C := SingleObj G))
      (𝟭 (SingleObj G)) (twist g)).obj (base G)).iso.hom =
      (base G).iso.hom ↔ g = 1 := by
  rw [matching]
  change (1 : G) * g = 1 ↔ _
  rw [one_mul]

end SHIGURE.Ariadne.Replace
