import Formal.SHIGURE.Part4.Ariadne.CycleTableObjects
import Formal.SHIGURE.Part4.Ariadne.CycleTableGroups
import Formal.SHIGURE.Part4.Ariadne.CycleClassClasses

/-! # All four permission sets in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

/-- The columns are ordered as in the table of Example 11.16. -/
def columns (g : Set design.Candidate → Nat) :=
  (g ∅, g {left}, g {right}, g Set.univ)

variable (T : A ≃ₗ[F] A)

/-- The unique object at empty scope gives the only class. -/
def emptyClass : Components (diagram T) design ∅ ≃ Unit where
  toFun _ := ()
  invFun _ := Repair.component ((pairs T ∅).symm (nonePairs.symm ()))
  left_inv x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact congrArg Repair.component (empty_unique T _ a)
  right_inv _ := rfl

/-- Any nonempty permission set permits a complete set of representatives. -/
theorem class_counts (n : Nat) (h : Nat.card (Classes T) = n) :
    columns (fun S => Nat.card (Components (diagram T) design S)) = (1,n,n,n) :=
  Prod.ext ((Nat.card_congr (emptyClass T)).trans Nat.card_unique)
    (Prod.ext ((Nat.card_congr (classEquiv T {left} ⟨left,rfl⟩)).trans h)
      (Prod.ext ((Nat.card_congr (classEquiv T {right} ⟨right,rfl⟩)).trans h)
        ((Nat.card_congr (classEquiv T Set.univ ⟨left,trivial⟩)).trans h)))

/-- Both transports have identical object counts, but different class counts. -/
theorem cycle_table :
    (∀ U : A ≃ₗ[F] A, columns (fun S => Nat.card (Repairs U S)) = (1,9,9,81)) ∧
    columns (fun S => Nat.card (Components (diagram shear) design S)) = (1,3,3,3) ∧
    columns (fun S => Nat.card (Components (diagram straight) design S)) = (1,9,9,9) := by
  refine ⟨fun U => ?_, class_counts shear 3
    ((Nat.card_congr shearClasses.toEquiv).trans (Nat.card_zmod 3)),
    class_counts straight 9 ((Nat.card_congr straightClasses.toEquiv).trans plane_card)⟩
  obtain ⟨a,b,c,d⟩ := object_counts U
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

end SHIGURE.Ariadne.RoundTrip
