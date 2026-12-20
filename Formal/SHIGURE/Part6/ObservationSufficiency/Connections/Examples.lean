import Formal.SHIGURE.Part5.Transport.SectionOrder
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Coherence
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Splitting

/-! # Composition-preserving lifts and the nonsplit extension in Chapter 15

## Implementation notes

Test the solution family on projection from a direct product and on reduction
from four to two elements. In the latter case all pointwise choices are ruled
out as coherent choices by the order calculation of Chapter 15, even though
that chapter gives explicit representatives. A different compatible subgroup
also exhibits an empty fiber.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Lifts.Examples

open SHIGURE.Transport.Lifting Multiplicative

variable (G Q : Type*) [Group G] [Group Q]

/-- For a direct product the solution with identity second component is
a compatible pointwise choice. -/
def product : Choice (MonoidHom.fst Q G) ⊤ ⊤ :=
  fun δ => realize _ _ δ ⟨⟨(δ.val, 1), trivial⟩, rfl⟩

/-- The product choice also respects all composite changes. -/
theorem product_coherent : Coherent (product G Q) := by
  intro x y
  apply Subtype.ext
  exact Prod.ext rfl (one_mul (1 : G)).symm

/-- The choice on a direct product gives an actual functorial section. -/
def productFunctor : FunctorSection (r := MonoidHom.fst Q G) (Γ := ⊤) (Δ := ⊤) le_top :=
  functorial le_top ⟨product G Q, product_coherent G Q⟩

/-- Explicit representatives in all solution fibers of reduction modulo two. -/
def pointwise : Choice Four.reduce ⊤ ⊤ :=
  fun δ => realize _ _ δ ⟨⟨Four.choose δ.val, trivial⟩, Four.choose.rightInverse_rightHom δ.val⟩

/-- No other selection of representatives can solve the composition problem.
Such a selection would yield the forbidden splitting of the original extension. -/
theorem no_coherent : ¬ ∃ s : Choice Four.reduce ⊤ ⊤, Coherent s := by
  rintro ⟨s, hs⟩
  apply Four.no_splitting
  exact ⟨{ toFun := fun δ => (change s ⟨δ, trivial⟩).val
           map_one' := congrArg Subtype.val hs.one
           map_mul' := fun x y => congrArg Subtype.val (hs ⟨x, trivial⟩ ⟨y, trivial⟩)
           rightInverse_rightHom := fun δ =>
             (lifts Four.reduce ⊤ (Δ := ⊤) ⟨δ, trivial⟩ (s ⟨δ, trivial⟩)).property }⟩

/-- The functor formulation likewise has no section for this projection. -/
theorem no_functor :
    ¬ Nonempty (FunctorSection (r := Four.reduce) (Γ := ⊤) (Δ := ⊤) le_top) := by
  rintro ⟨F⟩
  let s := (functorial le_top).symm F
  exact no_coherent ⟨s.val, s.property⟩

/-- A nonidentity visible change. -/
def visible : (⊤ : Subgroup (Multiplicative (ZMod 2))) := ⟨ofAdd 1, trivial⟩

/-- For the trivial compatible subgroup over the identity homomorphism,
the specified visible change admits no compatible lift at all. -/
theorem empty : ¬ Nonempty (Solution (MonoidHom.id _) ⊥ visible) := by
  rw [nonempty_iff, Subgroup.map_id]
  intro h
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg toAdd (Subgroup.mem_bot.mp h))

end SHIGURE.SolutionFamily.Lifts.Examples
