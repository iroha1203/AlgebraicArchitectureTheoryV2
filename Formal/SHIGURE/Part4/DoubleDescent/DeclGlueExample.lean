import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueTransport
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueConditions
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsExample

/-! # Conjugating unary operations and testing a supported equation -/

noncomputable section
namespace SHIGURE.DeclFields.Example
open CategoryTheory AlgebraicGeometry Copying Chapter3.OmittedLaw DeclarationContext
variable (S : Scheme.{0})

/-- Conjugation supplies both preservation squares for each unary operation. -/
def conjugation : Transport (rules S) where
  move d X Y e a := by
    cases d with
    | total f =>
      let i := e () (kept f)
      exact i.inv ≫ a ≫ i.hom
    | _ => exact PUnit.unit
  forward d X Y e a := by
    cases d with
    | total f =>
      let i := e () (kept f)
      change a ≫ i.hom = i.hom ≫ i.inv ≫ a ≫ i.hom
      exact (Iso.hom_inv_id_assoc i _).symm
    | _ => trivial
  backward d X Y e a := by
    cases d with
    | total f =>
      let i := e () (kept f)
      change (i.inv ≫ a ≫ i.hom) ≫ i.inv = i.inv ≫ a
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    | _ => trivial

/-- The primitive context used to read one of the two equations. -/
abbrev here (i : Bool) : DeclarationContext presentation := scope (.total i)

/-- The generating symbol occurs in its own scope. -/
theorem generator (i : Bool) : Declaration.total i ∈ (here i).declarations :=
  subset_closure _ (Set.mem_singleton _)

/-- Read the unary operation as an actual endomorphism. -/
def operation (i : Bool) (A : Model (rules S) (here i)) :
    A.carrier () (kept i) ⟶ A.carrier () (kept i) :=
  A.value (.total i) (generator i)

/-- Require the operation to act as identity on the entire carrier. -/
def fixes (i : Bool) : Condition (rules S) where
  refs := {.total i}
  test A := operation S i A = 𝟙 _
  invariant {A B} e h := by
    let t := (atSort (R := rules S) () (kept i)).mapIso e
    have w : operation S i A ≫ t.hom = t.hom ≫ operation S i B :=
      e.hom.pres _ (generator i)
    apply (cancel_epi t.hom).mp
    exact w.symm.trans (by rw [h, Category.id_comp]; exact (Category.comp_id _).symm)

/-- Each equation can be checked in one of the two pieces. -/
theorem together : SupportCover.Together primitiveCover (fun i => (fixes S i).refs) :=
  fun i => ⟨i, Set.singleton_subset_iff.mpr (Or.inr rfl)⟩

/-- Changing the operations to collapse both labels violates the supported equation. -/
theorem fixes_contrast [Nonempty S] :
    accepts (fixes S) withoutLaw (two S (𝟙 _)) ∧
    ¬ accepts (fixes S) withoutLaw (two S (collapse S)) := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  have w : collapse S = 𝟙 _ := h false (inside (symbol_covered false))
  apply (contrast S false).2
  change _ ≫ collapse S = collapse S ≫ _
  rw [w, Category.id_comp, Category.comp_id]

/-- The same two families are distinguished before gluing. -/
theorem local_contrast [Nonempty S] :
    acceptsLocally (fixes S) primitiveCover
      ((comparison (rules S) primitiveCover).obj (two S (𝟙 _))) ∧
    ¬ acceptsLocally (fixes S) primitiveCover
      ((comparison (rules S) primitiveCover).obj (two S (collapse S))) := by
  refine ⟨fun _ _ _ => rfl, fun h => (fixes_contrast S).2 ?_⟩
  intro i _
  exact h i i (inside (show Declaration.total i ∈ (piece i).declarations from Or.inr rfl))

end SHIGURE.DeclFields.Example
