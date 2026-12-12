import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePathTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Lifting a mixed square to all indexed primitive paths

## Implementation notes

The two routes each consist of two functors between actual model
categories. Reflect their comparison once along evaluation of the
target paths. This keeps the original nerve comparison and all four
evaluation isomorphisms visible in the characterization of the lift.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

universe u v w

variable {A B C D : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D]
  {P Q R S : Type w} (a : P ≃ Arrow A) (b : Q ≃ Arrow B) (c : R ≃ Arrow C) (d : S ≃ Arrow D)
  (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ C) (K : C ⥤ D) (χ : F ⋙ G ≅ H ⋙ K) (n : ℕ)

local notation "ev[" e "]" => Equivalence.functor (pathEquivalence e n)
local notation "leftRoute" => paste (map_evaluation a b F n) (map_evaluation b d G n)
local notation "rightRoute" => paste (map_evaluation a c H n) (map_evaluation c d K n)

/-- Theorem 7.7. The mixed comparison on complete primitive paths is
equipped with its evaluation equation on the original nerve. Keeping the
two together lets each specialization use the original four squares once. -/
structure PathInterchange where
  /-- The comparison is natural for all morphisms of primitive paths. -/
  iso : RawArrowPaths.map a b F n ⋙ RawArrowPaths.map b d G n ≅
    RawArrowPaths.map a c H n ⋙ RawArrowPaths.map c d K n
  /-- Evaluating the comparison recovers the original nerve square. -/
  paste_eq : Functor.isoWhiskerRight iso ev[d] ≪≫ rightRoute =
    leftRoute ≪≫ Functor.isoWhiskerLeft ev[a] (changeNerveMapIso χ n)

/-- Theorem 7.7 supplies the full comparison and its equation by lifting
the given model square through fully faithful evaluation. -/
def pathInterchange : PathInterchange a b c d F G H K χ n :=
  ⟨lift (Functor.FullyFaithful.ofFullyFaithful ev[d]) leftRoute rightRoute (changeNerveMapIso χ n),
    lift_paste (Functor.FullyFaithful.ofFullyFaithful ev[d]) leftRoute rightRoute
      (changeNerveMapIso χ n)⟩

/-- Theorem 7.7. No different path comparison can have the prescribed
evaluation on the whole nerve. -/
theorem PathInterchange.unique (e : PathInterchange a b c d F G H K χ n) :
    e = pathInterchange a b c d F G H K χ n := by
  have h := lift_unique (Functor.FullyFaithful.ofFullyFaithful ev[d]) leftRoute rightRoute
    (changeNerveMapIso χ n) e.iso e.paste_eq
  change e.iso = (pathInterchange a b c d F G H K χ n).iso at h
  exact (show ∀ x y : PathInterchange a b c d F G H K χ n, x.iso = y.iso → x = y from
    fun ⟨_, _⟩ ⟨_, _⟩ same => by cases same; rfl) _ _ h

end SHIGURE.PolynomialRealizations.FixedShared
