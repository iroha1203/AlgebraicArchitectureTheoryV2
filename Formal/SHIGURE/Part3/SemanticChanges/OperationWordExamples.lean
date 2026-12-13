import Formal.SHIGURE.Part3.SemanticChanges.OperationWordTranslation
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Rat.Cast.Order

/-! # Forward-domain counterexamples and the ledger of Example 7.3

## Implementation notes

Examples are kept out of the shared operation-word API. External ledger
parameters are fixed indices of named operations. Phantom ring parameters
on the one-sort types make their quiver instances unambiguous.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges

/-- Section 7.1: forgetting auxiliary state preserves every named operation. -/
theorem auxiliaryProjection_preserves {X Z E O : Type u}
    (T : E → X → X) (L : E → X → Z → Z) (o : X → O) :
    (∀ e x z, Prod.fst (T e x, L e x z) = T e (Prod.fst (x,z))) ∧
      (∀ (x : X) (z : Z), o (Prod.fst (x,z)) = o x) := by
  exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The auxiliary-state projection is noninjective under exactly the stated
nonemptiness and two-distinct-elements hypotheses of Section 7.1. -/
theorem auxiliaryProjection_not_injective {X Z : Type u} [Nonempty X]
    (z₀ z₁ : Z) (different : z₀ ≠ z₁) :
    ¬ Function.Injective (Prod.fst : X × Z → X) := by
  intro hinj
  obtain ⟨x⟩ := ‹Nonempty X›
  have hpair := @hinj (x, z₀) (x, z₁) rfl
  exact different (congrArg Prod.snd hpair)

namespace DomainExamples

/-- A single sort for the two domain counterexamples following Theorem 7.2. -/
inductive SortName : Type where
  | state

/-- One named operation is sufficient to distinguish forward preservation
from domain reflection. -/
instance : Quiver SortName where
  Hom _ _ := Unit

/-- The nowhere-defined operation has an empty declared domain. -/
def emptyDomain : PartialSystem SortName where
  State _ := Unit
  step _ _ := Part.none

/-- The everywhere-defined operation has the same state sets. -/
def fullDomain : PartialSystem SortName where
  State _ := Unit
  step _ x := Part.some x

/-- The same state map can preserve an empty source domain forward. -/
def emptyToFull : StateMap (WordTranslation.identity SortName) emptyDomain fullDomain where
  mapState _ := id

/-- A positive witness for the forward-only preservation predicate. -/
theorem emptyToFull_forward : ForwardSimulation emptyToFull := by
  intro s t e x hx
  exact False.elim hx

/-- A negative witness for reflection: a newly enabled operation need not
have been enabled at its source. -/
theorem emptyToFull_not_reflecting : ¬ ReflectsDomains emptyToFull := by
  intro reflects
  have htarget : (fullDomain.run
      (Quiver.Hom.toPath (a := SortName.state) (b := SortName.state) ()) ()).Dom := by
    simp only [Quiver.Hom.toPath, PartialSystem.run_cons, PartialSystem.run_nil,
      Part.bind_some, fullDomain, Part.some_dom]
  exact (reflects (s := SortName.state) (t := SortName.state) () ()).mpr htarget

/-- Reversing the same state map makes forward preservation fail. -/
def fullToEmpty : StateMap (WordTranslation.identity SortName) fullDomain emptyDomain where
  mapState _ := id

/-- A negative witness for the primitive forward-preservation condition. -/
theorem fullToEmpty_not_forward : ¬ ForwardSimulation fullToEmpty := by
  intro preserves
  obtain ⟨htarget, _⟩ := preserves
    (s := SortName.state) (t := SortName.state) () () True.intro
  exact htarget.2

end DomainExamples

namespace Ledger

variable (R : Type u) [CommRing R]

/-- Example 7.3: named operations include their fixed external parameter. -/
inductive SplitOperation where
  | apply (u : R)
  | compact (t : R)

/-- Example 7.3 alphabet. One state sort makes both split ledger generators loops so their words can
mix updates and compactions. -/
inductive SplitSort (R : Type u) : Type u where
  | state

/-- The split ledger has a single state sort and the displayed named edges. -/
instance splitQuiver : Quiver.{u} (SplitSort R) where
  Hom _ _ := SplitOperation R

/-- The indivisible ledger has only the `apply` operation. -/
inductive AtomicSort (R : Type u) : Type u where
  | state

/-- Distinct sort wrapper keeps the source and target quiver instances apart. -/
instance atomicQuiver : Quiver.{u} (AtomicSort R) where
  Hom _ _ := R

/-- The split state system, with arbitrary splitting and compaction scalars. -/
def split (lam μ : R) : @PartialSystem (SplitSort R) (splitQuiver R) where
  State _ := R × R
  step e x := Part.some <| match e with
    | .apply u => (x.1 + lam * u, x.2 + (1 - lam) * u)
    | .compact t => (x.1 + μ * t, x.2 - μ * t)

/-- Example 7.3 target system. A parameter acts by total addition on a single balance, giving the
execution semantics for translated updates. -/
def atomic : @PartialSystem (AtomicSort R) (atomicQuiver R) where
  State _ := R
  step u x := Part.some (x + u)

/-- `apply` translates to one edge and `compact` to the empty word. -/
def translation : @WordTranslation (SplitSort R) (AtomicSort R) (splitQuiver R) (atomicQuiver R) where
  onSort _ := AtomicSort.state
  onEdge e := match e with
    | .apply u => (.nil : @Quiver.Path (AtomicSort R) (atomicQuiver R) AtomicSort.state AtomicSort.state).cons u
    | .compact _ => .nil

/-- Example 7.3: the state projection reads the total balance. -/
def projection (lam μ : R) : StateMap (translation R) (split R lam μ) (atomic R) where
  mapState _ x := x.1 + x.2

/-- Example 7.3 observation. Summing the two balances makes compaction invisible and agrees with the
atomic read after projection. -/
def splitRead (x : R × R) : R := x.1 + x.2

/-- The indivisible-ledger observation is its sole stored balance. -/
def atomicRead (x : R) : R := x

/-- The state comparison leaves each external parameter unchanged; parameters
are fixed indices of the named-operation family. -/
def parameterMap : R → R := id

omit [CommRing R] in
/-- The translated `apply` edge carries exactly its original parameter. -/
theorem translation_apply_parameter (u : R) :
    (translation R).onEdge (s := SplitSort.state) (t := SplitSort.state) (.apply u) =
      (.nil : @Quiver.Path (AtomicSort R) (atomicQuiver R) AtomicSort.state AtomicSort.state).cons
        (parameterMap R u) := rfl

/-- Observation preservation is Equation (7.1)'s third clause. -/
theorem projection_observes (lam μ : R) (x : R × R) :
    atomicRead R ((projection R lam μ).mapState SplitSort.state x) = splitRead R x := rfl

/-- Example 7.3 simulation step. The split weights add to one and the compaction shifts cancel,
giving the execution clauses of (7.1). -/
theorem projection_forward (lam μ : R) : ForwardSimulation (projection R lam μ) := by
  intro s t e x hx
  cases e with
  | apply u =>
      refine ⟨⟨True.intro, True.intro⟩, ?_⟩
      change (x.1 + lam * u) + (x.2 + (1 - lam) * u) = (x.1 + x.2) + u
      rw [add_add_add_comm, ← add_mul, add_sub_cancel, one_mul]
  | compact t =>
      refine ⟨True.intro, ?_⟩
      change (x.1 + μ * t) + (x.2 - μ * t) = x.1 + x.2
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]

/-- All ledger operations are total, so domain reflection also holds. -/
theorem projection_reflects (lam μ : R) : ReflectsDomains (projection R lam μ) := by
  intro s t e x
  cases e with
  | apply u => exact ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
  | compact t => exact ⟨fun _ => True.intro, fun _ => True.intro⟩

/-- Theorem 7.2 applied to every finite split-ledger execution, including compaction. -/
theorem projection_word (lam μ : R)
    (w : @Quiver.Path (SplitSort R) (splitQuiver R) SplitSort.state SplitSort.state)
    (x : R × R) (hx : ((split R lam μ).run w x).Dom) :
    (projection R lam μ).mapState _ (((split R lam μ).run w x).get hx) =
      ((atomic R).run ((translation R).word w) (x.1 + x.2)).get
        (run_dom_forward (projection R lam μ) (projection_forward R lam μ) w x hx) := by
  exact run_value (projection R lam μ) (projection_forward R lam μ) w x hx

/-- Theorem 7.2 applies to the actual readout after every executable ledger
word, not just to a selected collection of updates. -/
theorem projection_word_observation (lam μ : R)
    (w : @Quiver.Path (SplitSort R) (splitQuiver R) SplitSort.state SplitSort.state)
    (x : R × R) (hx : ((split R lam μ).run w x).Dom) :
    atomicRead R (((atomic R).run ((translation R).word w) (splitRead R x)).get
      (run_dom_forward (projection R lam μ) (projection_forward R lam μ) w x hx)) =
      splitRead R (((split R lam μ).run w x).get hx) := by
  exact (projection_word R lam μ w x hx).symm

/-- The kernel witness exists over every commutative ring, including the zero ring. -/
theorem projection_kernel : (1 : R) + (-1) = 0 := add_neg_cancel _

/-- The noninjectivity conclusion of Example 7.3 needs only nontriviality. -/
theorem projection_not_injective [Nontrivial R] :
    ¬ Function.Injective (fun x : R × R => x.1 + x.2) := by
  intro hinj
  have hpair := @hinj (1, -1) (0, 0)
    (show (1 : R) + (-1) = 0 + 0 by simp only [add_neg_cancel, add_zero])
  exact one_ne_zero (congrArg Prod.fst hpair)

/-- The first stage of the publicly observable refined update. -/
def writeB (lam u : R) (x : R × R) : R × R := (x.1 + lam * u, x.2)

/-- The second stage of the publicly observable refined update. -/
def writeC (lam u : R) (x : R × R) : R × R := (x.1, x.2 + (1 - lam) * u)

/-- The two refined stages compose to the original split-ledger update. -/
theorem writeC_writeB (lam u : R) (x : R × R) :
    writeC R lam u (writeB R lam u x) = (x.1 + lam * u, x.2 + (1 - lam) * u) := rfl

/-- The intermediate `writeB` observation over `ℚ` is `x+1`, and is neither
endpoint observation of the indivisible update by two. -/
theorem intermediate_read (x : ℚ) :
    x + (1 / 2 : ℚ) * 2 = x + 1 ∧ x + 1 ≠ x ∧ x + 1 ≠ x + 2 := by
  have hhalf : (1 / 2 : ℚ) * 2 = 1 := div_mul_cancel₀ 1 (by decide)
  refine ⟨by rw [hhalf], ?_, ?_⟩
  · intro heq
    have hone : (1 : ℚ) = 0 := add_left_cancel (heq.trans (add_zero x).symm)
    exact one_ne_zero hone
  · intro heq
    have hone : (1 : ℚ) = 2 := add_left_cancel heq
    exact (by decide : (1 : ℚ) ≠ 2) hone

/-- Example 7.3's actual intermediate `read` is neither the before nor the
after observation of the indivisible update by two. -/
theorem writeB_intermediate_read (x : ℚ × ℚ) :
    splitRead ℚ (writeB ℚ (1 / 2) 2 x) = splitRead ℚ x + 1 ∧
      splitRead ℚ (writeB ℚ (1 / 2) 2 x) ≠ splitRead ℚ x ∧
      splitRead ℚ (writeB ℚ (1 / 2) 2 x) ≠
        splitRead ℚ (writeC ℚ (1 / 2) 2 (writeB ℚ (1 / 2) 2 x)) := by
  have hhalf : (1 / 2 : ℚ) * 2 = 1 := div_mul_cancel₀ 1 (by decide)
  have hother : (1 - (1 / 2 : ℚ)) * 2 = 1 := by
    rw [sub_mul, one_mul, hhalf, ← one_add_one_eq_two, add_sub_cancel_right]
  have hbefore : splitRead ℚ (writeB ℚ (1 / 2) 2 x) = splitRead ℚ x + 1 := by
    change (x.1 + (1 / 2 : ℚ) * 2) + x.2 = (x.1 + x.2) + 1
    rw [hhalf, add_right_comm]
  have hafter : splitRead ℚ (writeC ℚ (1 / 2) 2 (writeB ℚ (1 / 2) 2 x)) =
      splitRead ℚ x + 2 := by
    change (x.1 + (1 / 2 : ℚ) * 2) + (x.2 + (1 - (1 / 2 : ℚ)) * 2) =
      (x.1 + x.2) + 2
    rw [hhalf, hother, add_add_add_comm, one_add_one_eq_two]
  rw [hbefore, hafter]
  exact ⟨rfl, (intermediate_read (splitRead ℚ x)).2.1,
    (intermediate_read (splitRead ℚ x)).2.2⟩

end Ledger

end SHIGURE.SemanticChanges
