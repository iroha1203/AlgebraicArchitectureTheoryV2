import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveOutputRuleFamily
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic

/-! # Transporting the state map of an output record

## Implementation notes

For Definition 8.1 the walking arrow gives a change of base between distinct
fibers. A discrete base would only test identity arrows. Each fiber has one
record and both endpoint comparisons are fixed. Varying the state map at
the second vertex isolates the commutativity required by `StateSquare`.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveOutputRules

open CategoryTheory SHIGURE.SemanticChanges

/-- The unique record of Definition 8.1 is carried to the unique record at the next vertex. -/
private abbrev records :=
  ((Functor.const (Fin 2)).obj (Cat.of (Discrete Unit))).toPseudoFunctor'

/-- The set semantics of Definition 8.1 transports all carriers and functions unchanged. -/
private abbrev states := ((Functor.const (Fin 2)).obj (Cat.of Type)).toPseudoFunctor'

/-- Read the actual Boolean state function at each vertex as a change of Construction 7.4. -/
private abbrev readout (state : Fin 2 → (Bool ⟶ Bool)) (a : Fin 2) :
    Discrete Unit ⥤ ChangeGroupoid Type :=
  (Functor.const _).obj (change Type (state a))

/-- Both endpoint projections of `readout` are constant at `Bool`, so the same
identity comparisons satisfy the transport laws of Definition 8.1 at either endpoint. -/
private def endpoint : EndpointTransport records states
    (fun _ => (Functor.const (Discrete Unit)).obj Bool) where
  iso _ _ := Iso.refl Bool
  naturality := by intro a b f x y t; rfl
  unit _ _ := rfl
  composition _ _ _ := rfl

/-- Definition 8.1, positive and negative tests of `StateSquare` with no external
assumptions. On the arrow from zero to one, negation changes the image of `false`
even though both endpoint transports still satisfy all their laws. -/
theorem state_square_identity_and_flip :
    StateSquare records states (readout (fun _ => 𝟙 Bool)) endpoint endpoint ∧
    ¬ StateSquare records states
      (readout (fun a => if a = 0 then 𝟙 Bool else ↾Bool.not)) endpoint endpoint := by
  constructor
  · intro a b f x
    rfl
  · intro square
    let step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    have h : (𝟙 Bool) = ↾Bool.not := square step (Discrete.mk ())
    have eq : false = true := congrArg (fun f : Bool ⟶ Bool => f false) h
    exact Bool.noConfusion eq

end SHIGURE.ConstrainedChanges.PrimitiveOutputRules
