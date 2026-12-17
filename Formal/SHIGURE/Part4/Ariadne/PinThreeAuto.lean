import Formal.SHIGURE.Part4.Ariadne.PinThreeValues

/-! # An isolated vertex changes the repair groupoid in Proposition 11.10

## Implementation notes

The new vertex carries a translation while every edge still lies at the
fixed vertex. We use an actual reidentification so that faithfulness of
a putative inverse functor detects this extra automorphism. The shared
value of a repair alone cannot detect it.
-/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower CategoryTheory
variable (E : Type) (b allow : Bool)

/-- In the original example of Proposition 11.10 the fixed vertex
determines every component of an endomorphism of a repair. -/
theorem endo_eq_id (q : Obj E Empty b allow) (f : q ⟶ q) : f = 𝟙 q := by
  apply Reident.ext
  intro x
  cases x with
  | base => exact f.fixed .base rfl
  | isolated i => exact i.elim

/-- The extra automorphism in Proposition 11.10 translates by one at
the isolated vertex. Each edge square is unchanged at the base. -/
def isolatedShift (q : Obj E Unit b allow) : Reident q q where
  app x := match x with
    | .base => 1
    | .isolated _ => AffineTower.translate F (1 : F)
  fixed x hx := by
    change x = Node.base at hx
    subst x
    rfl
  square e := by
    rw [← loop_name E Unit e]
    exact Reident.square (𝟙 q) (loop E Unit (name E Unit e))

/-- The component of `isolatedShift` at the new vertex moves zero to one. -/
theorem isolatedShift_ne_id (q : Obj E Unit b allow) :
    isolatedShift E b allow q ≠ 𝟙 q := by
  intro h
  have ht : AffineTower.translate F (1 : F) = 1 :=
    congrArg (fun f : Reident q q => f.app (.isolated ())) h
  exact one_ne_zero ((vector_translate (k := F) (1 : F)).symm.trans (congrArg vector ht))

/-- Proposition 11.10. For either permission and either choice of words,
the zero shared value is realized. Adding an isolated vertex gives that
repair an automorphism which no equivalence can send to the identity.
The argument allows arbitrary extra internal loops on both sides. -/
theorem no_equivalence_isolated (E E' : Type) (b b' allow : Bool) :
    ¬ Nonempty (Obj E Empty b allow ≌ Obj E' Unit b' allow) := by
  rintro ⟨e⟩
  obtain ⟨q, _⟩ := (shared_iff E' Unit b' allow 0).mpr (fun _ => rfl)
  apply isolatedShift_ne_id E' b' allow q
  apply e.inverse.map_injective
  rw [e.inverse.map_id]
  exact endo_eq_id E b allow _ _

end SHIGURE.Ariadne.Pin.Three
