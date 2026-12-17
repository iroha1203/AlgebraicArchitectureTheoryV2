import Formal.SHIGURE.Part4.Ariadne.CyclePullClasses
import Formal.SHIGURE.Part4.Ariadne.CyclePullAut
import Formal.SHIGURE.Part4.Ariadne.CycleTableCounts

/-! # Discrepancy at empty scope in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory

/-- Every seam has a line of automorphisms for the shear. -/
def pullShearAut (a : Ordinary shear) : Aut a ≃* Multiplicative F :=
  (pullAut shear a).trans (AddEquiv.toMultiplicative shearFixed.toAddEquiv)

/-- Every seam has a plane of automorphisms for the identity. -/
def pullStraightAut (a : Ordinary straight) : Aut a ≃* Multiplicative A :=
  (pullAut straight a).trans (AddEquiv.toMultiplicative straightFixed.toAddEquiv)

/-- The ordinary pullback has three or nine components at empty scope.
The actual global repair groupoid has only one in either case. -/
theorem discrepancy :
    Nat.card (PullClasses shear) = 3 ∧
    Nat.card (Components (diagram shear) design ∅) = 1 ∧
    Nat.card (PullClasses straight) = 9 ∧
    Nat.card (Components (diagram straight) design ∅) = 1 :=
  ⟨(Nat.card_congr ((pullClasses shear).trans shearClasses.toEquiv)).trans (Nat.card_zmod 3),
    (Nat.card_congr (emptyClass shear)).trans Nat.card_unique,
    (Nat.card_congr ((pullClasses straight).trans straightClasses.toEquiv)).trans plane_card,
    (Nat.card_congr (emptyClass straight)).trans Nat.card_unique⟩

/-- An equivalence would force every seam to be isomorphic to every other. -/
theorem no_equivalence (T : A ≃ₗ[F] A) (h : Nat.card (PullClasses T) ≠ 1) :
    IsEmpty (Ordinary T ≌ Repairs T ∅) := by
  constructor
  intro E
  letI : Unique (PullClasses T) := {
    default := Quotient.mk _ (crossing T 0)
    uniq := by
      intro x
      refine Quotient.inductionOn x ?_
      intro a
      exact Quotient.sound ⟨E.functor.preimageIso
        (eqToIso (empty_unique T (E.functor.obj a) (E.functor.obj (crossing T 0))))⟩ }
  exact h Nat.card_unique

end SHIGURE.Ariadne.RoundTrip
