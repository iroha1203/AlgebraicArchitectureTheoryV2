import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionPull

/-! # Detecting the coefficient equations of Theorem 10.6

## Implementation notes

After pulling each restricted edge back to the test scheme, the
middle exchange cancels. Joint faithfulness is used on the diagonal
and on the triple fiber product separately. No faithfulness of a
single piece is required.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w
variable {C : Type u} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}

namespace DiagramRestriction
variable [HasPullbacks C] {I : Type w} {D : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  (R : ∀ i, DiagramRestriction F (D i)) {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- Conjugating the unit on a chart preserves and reflects its equation. -/
private theorem unit_test {E : Type b} [Category.{a} E] {A B : E} (e : A ≅ B)
    (m : B ⟶ B) : e.hom ≫ m ≫ e.inv = 𝟙 _ ↔ m = 𝟙 _ := by
  rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp]
  simpa only [Category.comp_id] using (cancel_epi e.hom (g := m) (h := 𝟙 B))

/-- The two middle changes of identification cancel on the triple intersection. -/
private theorem triple_test {E : Type b} [Category.{a} E] {A B C A' B' C' : E}
    (e : A' ≅ A) (d : B' ≅ B) (c : C' ≅ C)
    (m : A ⟶ B) (n : B ⟶ C) (l : A ⟶ C) :
    (e.hom ≫ m ≫ d.inv) ≫ d.hom ≫ n ≫ c.inv = e.hom ≫ l ≫ c.inv ↔ m ≫ n = l := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, cancel_epi,
    ← Category.assoc, cancel_mono]

/-- Preservation of the coefficient tests on a single declaration piece. -/
theorem valid_move (L : DiagramRestriction F G) (A : Raw F f) (h : valid F f A) :
    valid G f ((L.reduct f).move A) := by
  constructor
  · intro i
    erw [L.pull_edge, unit_test, h.1, CategoryTheory.Functor.map_id]
    rfl
  · intro i j k
    rw [L.pull_edge, L.pull_edge, L.pull_edge, triple_test, ← Functor.map_comp, h.2]

/-- The original diagonal and triple equations of Definition 10.4 are
equivalent to the equations on all pieces of a jointly faithful family. -/
theorem valid_iff_joint
    (H : ∀ Y : C, (Functor.pi' fun i => (R i).cut Y).Faithful) (A : Raw F f) :
    valid F f A ↔ Transition.Family.valid (fun i => source (D i) f)
      (fun i => target (D i) f) (fun i => valid (D i) f) ((jointChange R f).move A) := by
  change valid F f A ↔ ∀ i, valid (D i) f (((R i).reduct f).move A)
  refine ⟨fun h i => valid_move f (R i) A h, fun h => ⟨?_, ?_⟩⟩
  · intro i
    haveI := H (U i)
    apply (Functor.pi' fun a => (R a).cut (U i)).map_injective
    rw [CategoryTheory.Functor.map_id]
    funext a
    have h' := (h a).1 i
    erw [(R a).pull_edge, unit_test] at h'
    exact h'
  · intro i j k
    let Y := pullback (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k))
    haveI := H Y
    apply (Functor.pi' fun a => (R a).cut Y).map_injective
    rw [Functor.map_comp]
    funext a
    have h' := (h a).2 i j k
    rw [(R a).pull_edge, (R a).pull_edge, (R a).pull_edge, triple_test] at h'
    exact h'

end DiagramRestriction
end SHIGURE.CoeffPairs.Nerve
