import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionTests
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeNames
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveData

/-! # Detecting coefficient descent on a declaration cover in Theorem 10.6

## Implementation notes

The signatures in Definition 10.4 vary with the declaration piece, so
we use a dependent product. Bundling the raw transitions keeps both
overlap projections and permits testing the equations after restriction.
Bundling only coherent families would assume the equations to be detected.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected
universe u v
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- The first coefficient restriction at each context of Definition 10.4. -/
abbrev pieceSource (i : K.Index) := source C (signature (K.piece i))

/-- The second coefficient restriction at each context of Definition 10.4. -/
abbrev pieceTarget (i : K.Index) := target C (signature (K.piece i))

/-- Restrict a coefficient transition and its maps to every declaration piece. -/
def jointReduct : Raw C (signature U) ⥤
    Transition.Family.Raw (pieceSource C K) (pieceTarget C K) :=
  Functor.pi' (fun i : K.Index => (reduct C (SheafBridge.inclusion (K.subset i))).apply) ⋙
    Transition.Family.bundle (pieceSource C K) (pieceTarget C K)

/-- Evaluating the family recovers the named reduct, including its action on maps. -/
theorem jointReduct_atIndex (i : K.Index) :
    jointReduct C K ⋙ Transition.Family.atIndex (pieceSource C K) (pieceTarget C K) i =
      (reduct C (SheafBridge.inclusion (K.subset i))).apply := rfl

/-- The declaration cover in Theorem 10.6 detects the diagonal and triple equations
on every common lifted test because each retained sort occurs in a piece. -/
theorem valid_iff_jointReduct (A : Raw C (signature U)) :
    valid C (signature U) A ↔
      Transition.Family.valid (pieceSource C K) (pieceTarget C K)
        (fun i => valid C (signature (K.piece i))) ((jointReduct C K).obj A) := by
  refine reduct_detect C A (ρ := fun i : K.Index => signature (K.piece i))
    (fun i => SheafBridge.inclusion (K.subset i)) ?_
  intro s
  obtain ⟨i, hi⟩ := K.covers s.property
  exact ⟨i, ⟨s.val, hi⟩, rfl⟩

/-- In Theorem 10.6 equality of maps can be checked on the declaration pieces
even before imposing the coefficient equations. -/
instance jointReductFaithful : (jointReduct C K).Faithful where
  map_injective := by
    intro A B f g h
    apply Transition.hom_ext
    funext a
    apply SheafStructure.Hom.ext
    funext s
    obtain ⟨i, hi⟩ := K.covers s.property
    exact congrArg (fun k => (k.app i a).onSort ⟨s.val, hi⟩) h

end SHIGURE.SheafCover.Nerve
