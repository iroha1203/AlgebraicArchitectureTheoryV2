import Formal.SHIGURE.Part1.StructureCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticExample
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearStateFamilies

/-! # Linear endomorphisms of the doubling example

## Implementation notes

In the rank-one example for Proposition 7.9 the unique sort is a state sort.
We give the maps as natural linear families before evaluating them in the
Part I structure. Declaring the state sort fixed would exclude both maps
over the integers. Definition 6.1 needs only linearity for its arithmetic.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticExample

open RealizationFamilies

variable (H : NaturalLinearStateFamily ℤ (id : signature.SortType → signature.SortType)
  (fun _ => 1) (fun _ => 1)) (S : Type) [CommRing S] [Algebra ℤ S]

/-- Read the unary primitive of `scaling 2` as scalar multiplication on the free module. -/
private theorem doubling_total (x : Assignment (fun _ : signature.SortType => Fin 1 → S) [()]) :
    ((scaling 2).toStructure S).total () x = algebraMap ℤ S 2 • x .here := by
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

/-- Every linear state family of Proposition 7.9 intertwines the sole primitive
of the doubling example on each test algebra. -/
def doublingMap : StructureMap ((scaling 2).toStructure S) ((scaling 2).toStructure S) where
  onSort := H.app S
  total_comm op x := by
    cases op
    rw [doubling_total, doubling_total]
    exact H.app_smul S () (algebraMap ℤ S 2) (x .here)
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q := nomatch q

/-- The zero linear family gives a possibly noninvertible map in Setting 7.1. -/
def zeroFamily : NaturalLinearStateFamily ℤ (id : signature.SortType → signature.SortType)
    (fun _ => 1) (fun _ => 1) :=
  fun _ => { app := fun _ _ _ => 0
             naturality := fun f _ _ => map_zero f }

/-- Negating every state gives a natural linear family for the moving sort of Proposition 7.9. -/
def negFamily : NaturalLinearStateFamily ℤ (id : signature.SortType → signature.SortType)
    (fun _ => 1) (fun _ => 1) :=
  fun _ => { app := fun _ _ _ => -LinearMap.id
             naturality := fun f x j => map_neg f (x j) }

/-- The state map of `negFamily` is its own inverse as a structure map on every test. -/
theorem neg_comp_neg :
    (doublingMap negFamily S).comp (doublingMap negFamily S) =
      StructureMap.id ((scaling 2).toStructure S) := by
  apply StructureMap.ext
  intro s x
  funext j
  exact neg_neg (x j)

/-- The integer unit witnesses that `negFamily` moves the actual carrier. -/
theorem neg_ne_id :
    doublingMap negFamily ℤ ≠ StructureMap.id ((scaling 2).toStructure ℤ) := by
  intro h
  have e := congrArg (fun f : StructureMap ((scaling 2).toStructure ℤ)
      ((scaling 2).toStructure ℤ) => f.onSort () (fun _ => 1) 0) h
  exact (by decide : -(1 : ℤ) ≠ 1) e

/-- Setting 7.1 includes `zeroFamily`, which identifies two distinct integer states. -/
theorem zero_not_injective : ¬ Function.Injective ((doublingMap zeroFamily ℤ).onSort ()) := by
  intro hinj
  have e := hinj (a₁ := fun _ => (0 : ℤ)) (a₂ := fun _ => (1 : ℤ)) rfl
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (congrFun e 0)

variable {Γ : List signature.SortType} {s : signature.SortType}
  (x : Assignment ((scaling 2).toStructure S).carrier Γ) (p : PolynomialTerm ℤ signature Γ s)

/-- The three arithmetic cases of Definition 6.1 follow from the linearity of
`doublingMap` on each test algebra, for arbitrary contexts and terms. -/
theorem doublingMap_value :
    (doublingMap H S).onSort s (((scaling 2).arithmetic (RingHom.id ℤ) S).value x p) =
      ((scaling 2).arithmetic (RingHom.id ℤ) S).value (x.map (doublingMap H S).onSort) p := by
  apply CarrierArithmetic.value_map
  · intro t
    funext j
    exact congrFun (map_zero ((H t).app S)) ⟨j⟩
  · intro t a b
    exact H.app_add S t a b
  · intro t r a
    exact H.app_smul S t (algebraMap ℤ S r) a

/-- Under `zeroFamily` every Definition 6.1 term evaluates to zero on the mapped input. -/
theorem value_zero :
    ((scaling 2).arithmetic (RingHom.id ℤ) S).value (x.map (doublingMap zeroFamily S).onSort) p =
      (0 : Fin 1 → S) :=
  (doublingMap_value zeroFamily S x p).symm

/-- Under `negFamily` every Definition 6.1 term changes sign on the mapped input. -/
theorem value_neg :
    ((scaling 2).arithmetic (RingHom.id ℤ) S).value (x.map (doublingMap negFamily S).onSort) p =
      (fun j => -((scaling 2).arithmetic (RingHom.id ℤ) S).value x p j) :=
  (doublingMap_value negFamily S x p).symm

end SHIGURE.PolynomialRealizations.ArithmeticExample
