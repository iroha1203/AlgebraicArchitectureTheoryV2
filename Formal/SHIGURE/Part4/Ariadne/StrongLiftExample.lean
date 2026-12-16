import Formal.SHIGURE.Part4.Ariadne.StrongLiftTransport
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.SingleObj

/-! # Strong lifts need not have bijective transport in Setting 11.1

## Implementation notes

Adjoin a terminal object to a one-object abelian group. The first
projection kills all loops and preserves the terminal arrow. Take the
identity as the second projection. Every transported element is an
automorphism, but even distinct loops have the same transport.
-/

noncomputable section
namespace SHIGURE.Ariadne.TerminalExample
open CategoryTheory
universe u
variable (G : Type u) [CommGroup G]

/-- The source with its entire group of loops. -/
abbrev source := WithTerminal.of (SingleObj.star G)

/-- The first projection forgets loops. -/
def collapse : WithTerminal (SingleObj G) ⥤ WithTerminal (SingleObj G) :=
  WithTerminal.map ((Functor.const _).obj (SingleObj.star G))

/-- The actual edge to the adjoined terminal object. -/
def edge : source G ⟶ WithTerminal.star := PUnit.unit

/-- This edge is strong over the composite projection. -/
theorem strong : Strong (collapse G ⋙ 𝟭 _) (edge G) := by
  refine { universal_property' := ?_ }
  intro Z u g hg
  cases Z with
  | of z => exact (u : PEmpty).elim
  | star =>
    have eu : u = PUnit.unit := Subsingleton.elim (α := PUnit) _ _
    have eg : g = edge G := Subsingleton.elim (α := PUnit) _ _
    subst u g
    exact ⟨𝟙 _, ⟨IsHomLift.map (collapse G ⋙ 𝟭 _) (𝟙 WithTerminal.star), Category.comp_id _⟩,
      fun _ _ => Subsingleton.elim (α := PUnit) _ _⟩

/-- The projection of the edge is strong over the identity. -/
theorem projected : Strong (𝟭 _) ((collapse G).map (edge G)) := by
  refine { universal_property' := ?_ }
  intro Z u g hg
  refine ⟨u, ⟨IsHomLift.map (𝟭 _) u, by
    exact @IsHomLift.eq_of_isHomLift _ _ _ _ (𝟭 _) _ _ _ g hg⟩, ?_⟩
  rintro k ⟨hk, _⟩
  exact (IsHomLift.eq_of_isHomLift (𝟭 _) u k).symm

/-- A source loop in the actual kernel. -/
def loop (g : G) : Vertical (collapse G) (source G) :=
  ⟨⟨g, (g⁻¹ : G), inv_mul_cancel g, mul_inv_cancel g⟩, Aut.ext rfl⟩

/-- The source kernel is commutative as required in Setting 11.1. -/
theorem source_comm (a b : Vertical (collapse G) (source G)) : a * b = b * a :=
  arrow_injective (@mul_comm G _ (arrow a) (arrow b))

/-- The target kernel is trivial. -/
theorem target_unique (a b : Vertical (collapse G) WithTerminal.star) : a = b :=
  arrow_injective (Subsingleton.elim (α := PUnit) _ _)

/-- Transport loses the entire nontrivial group, despite both strong properties. -/
theorem not_injective [Nontrivial G] :
    ¬ Function.Injective (Strong.transport (Strong.first (strong G) (projected G))) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro h
  have e := h (a₁ := loop G g) (a₂ := loop G 1)
    (target_unique G _ _)
  exact hg (congrArg arrow e)

/-- For the constant projection the same edge fails the strong property:
the identity of its source would have to factor through the new object. -/
theorem not_strong_const :
    ¬ Strong ((Functor.const (WithTerminal (SingleObj G))).obj (source G)) (edge G) := by
  intro h
  obtain ⟨f, _⟩ := Strong.factor h (𝟙 (source G)) (𝟙 (source G))
    (by simp)
  exact (f : PEmpty).elim

end SHIGURE.Ariadne.TerminalExample
