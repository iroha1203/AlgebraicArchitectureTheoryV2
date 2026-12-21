import Formal.SHIGURE.Part7.LocalReconstruction.TotalReading
import Formal.SHIGURE.Part7.LocalReconstruction.LocalExamples
import Formal.SHIGURE.Part7.FiniteDetermination.UnaryPowers

/-! # What the state graphs of a total arrow can detect (§22.2)

## Implementation notes

We vary the interpretation while retaining one fixed state on a
singleton. The successor model separates the same exponents after
taking the quotient by derivable equivalence. In the opposite direction,
an idempotent comparison on a two-element carrier shows that reading
the total category retains genuinely noninvertible arrows.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Translated

open CategoryTheory Chapter2.IdempotentSwap FiniteDetermination.UnaryPowers SemanticChanges

/-- A fixed endpoint for every power of the unrestricted unary operation. -/
def point : TotalModel.{0} := TotalModel.ofModel unrestricted (model Unit id)

/-- Each exponent gives a genuine total arrow between the same two objects. -/
def pointArrow (n : ℕ) : point ⟶ point :=
  TotalModel.homMk (arrow n) (ObjectProperty.homMk {
    onSort := fun _ _ => ()
    total_comm := fun _ _ => Subsingleton.elim (α := Unit) _ _
    relation_mem := fun r => nomatch r
    partial_mem := fun p => nomatch p
    partial_comm := fun p => nomatch p
    quantity_comm := fun q => nomatch q })

/-- The quotient interpretations are still distinguished after local reading. -/
theorem distinguish : Function.Injective (fun n => reading.map (pointArrow n)) := by
  intro m n h
  exact arrow_injective (congrArg (fun f : reading.obj point ⟶ reading.obj point => f.base) h)

/-- The graph of the *state arrow*, with the target pulled back along the
stored interpretation, has the same unique pair for every exponent. -/
theorem point_graph (n : ℕ) (x y : Unit) :
    ((reading.map (pointArrow n)).fiber).table.graph () x y := by
  rw [MapTable.graph_iff]
  exact Subsingleton.elim (α := Unit) _ _

/-- Both the interpreted operation and the state component give identical
observations, although the total arrows are different. -/
theorem same_observations {m n : ℕ} (h : m ≠ n) :
    reading.map (pointArrow m) ≠ reading.map (pointArrow n) ∧
    (∀ x y : Unit, graph id m x y ↔ graph id n x y) ∧
    (∀ x y : Unit, (reading.map (pointArrow m)).fiber.table.graph () x y ↔
      (reading.map (pointArrow n)).fiber.table.graph () x y) :=
  ⟨fun e => h (distinguish e), singleton m n,
    fun x y => iff_of_true (point_graph m x y) (point_graph n x y)⟩

section Singular

open Pseudofunctor.CoGrothendieck

/-- At a fixed theory the vertical inclusion preserves distinct state maps. -/
theorem vertical_injective {T : Theory} {X Y : Model T} :
    Function.Injective (fun f : X ⟶ Y => (ι setTheorySemantics T).map f) := by
  intro f g h
  simpa [cancel_mono, ← Cat.Hom.toNatIso_hom, ← Cat.Hom.toNatIso_inv] using
    ((Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h).2

/-- The two-element example has a noninvertible endomorphism even in the
local total category. Its state map is idempotent and changes the value true. -/
theorem constant_not_iso :
    ¬ IsIso (reading.map ((ι setTheorySemantics GraphExamples.theory).map GraphExamples.constant)) := by
  let c := GraphExamples.constant
  let V := ι setTheorySemantics GraphExamples.theory
  have hc : c ≫ c = c := Model.hom_ext fun _ _ => rfl
  have hne : c ≠ 𝟙 _ := by
    intro h
    exact Bool.false_ne_true (congrArg
      (fun f : GraphExamples.model true ⟶ GraphExamples.model true => f.hom.onSort () true) h)
  intro h
  have e : reading.map (V.map c) = 𝟙 _ := by
    apply (cancel_mono (reading.map (V.map c))).mp
    rw [Category.id_comp, ← reading.map_comp, ← V.map_comp, hc]
  apply hne
  apply vertical_injective
  apply (homEquiv _ _).injective
  change reading.map (V.map c) = reading.map (V.map (𝟙 _))
  rw [V.map_id, reading.map_id]
  exact e

end Singular

end SHIGURE.Reconstruction.Translated
