import Formal.SHIGURE.Part3.ConstrainedChanges.GeneralChangePaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # Costs and infima of admissible paths (Appendix E.1)

## Implementation notes

A functor to the discrete category on the extended nonnegative reals encodes
exactly an invariant cost on the witnessed changes of §8.4. A cost on the
underlying semantic arrows alone could identify different witnesses. We retain
both endpoint identifications in `GeneralFixedPath`, even for an empty path.
A set at each length can test all intermediate and terminal evaluations at
once, including evaluations depending on the chosen identifications.
The comparison with `GeneralFixedEvaluatedPath` below makes the §8.4 case
explicit. Taking the infimum over these sets allows unbounded lengths and an
arbitrary universe of witnesses.

Costs use `ℝ≥0∞` so nonnegativity is automatic under finite sums and arbitrary
infima, including the infimum of the empty set. The order isomorphism
`costOrderIso` compares this value type directly with the nonnegative part of
`EReal`. It preserves and reflects the order used to characterize the infimum.

The counterexample uses distinct constant functions from a singleton to the
natural numbers. Their endpoints have different cardinalities. This rules
out unintended composites even after allowing arbitrary connecting isomorphisms.
-/

universe c ch e eh v

noncomputable section

namespace SHIGURE.AdmissiblePathsCosts

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
open scoped ENNReal

/-- The nonnegative extended reals used in E.1 identify with the entire
nonnegative interval in `EReal`, including its top element. -/
def costOrderIso : ℝ≥0∞ ≃o Set.Ici (0 : EReal) where
  toFun x := ⟨x, EReal.coe_ennreal_nonneg x⟩
  invFun y := y.val.toENNReal
  left_inv x := EReal.toENNReal_coe (x := x)
  right_inv y := Subtype.ext (EReal.coe_toENNReal y.property)
  map_rel_iff' := EReal.coe_ennreal_le_coe_ennreal_iff

/-- Simplification reads a cost in the ambient order by the canonical coercion. -/
@[simp] theorem costOrderIso_apply (x : ℝ≥0∞) : (costOrderIso x).val = (x : EReal) := rfl

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]

/-- The one-step cost of E.1, with comparison invariance expressed by functoriality. -/
abbrev StepCost (E : Type e) [Groupoid.{eh} E] := E ⥤ Discrete ℝ≥0∞

/-- E.1 accepts every cost function invariant under isomorphisms of the rule groupoid. -/
def ofInvariant (c : E → ℝ≥0∞) (h : ∀ ⦃x y : E⦄, (x ≅ y) → c x = c y) : StepCost E where
  obj x := ⟨c x⟩
  map f := Discrete.eqToHom' (h (asIso f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Each comparison induces equality of the costs in E.1. -/
theorem comparison_cost (c : StepCost E) {x y : E} (f : x ⟶ y) :
    (c.obj x).as = (c.obj y).as :=
  Discrete.eq_of_hom (c.map f)

/-- The functor presentation imposes exactly the invariance required by E.1. -/
theorem stepCost_iff (c : E → ℝ≥0∞) :
    (∃ d : StepCost E, ∀ x, (d.obj x).as = c x) ↔
      ∀ ⦃x y : E⦄, (x ≅ y) → c x = c y := by
  constructor
  · rintro ⟨d, hd⟩ x y i
    rw [← hd x, ← hd y]
    exact comparison_cost d i.hom
  · intro h
    exact ⟨ofInvariant c h, fun _ => rfl⟩

/-- E.1 permits identical charges on isomorphic witnesses. The fee that
reads their different names fails to define a cost on this same groupoid. -/
theorem witness_comparison_test :
    (∃ d : StepCost (Core (Codiscrete Bool)), ∀ x, (d.obj x).as = 1) ∧
    ¬ ∃ d : StepCost (Core (Codiscrete Bool)), ∀ x, (d.obj x).as = if x.of.as then 1 else 0 := by
  constructor
  · exact (stepCost_iff (fun _ : Core (Codiscrete Bool) => 1)).mpr (fun _ _ _ => rfl)
  · rintro ⟨d, hd⟩
    let x : Core (Codiscrete Bool) := ⟨⟨false⟩⟩
    let y : Core (Codiscrete Bool) := ⟨⟨true⟩⟩
    let f : x ⟶ y := ⟨⟨(), (), rfl, rfl⟩⟩
    have eq := comparison_cost d f
    rw [hd, hd] at eq
    exact (zero_ne_one : (0 : ℝ≥0∞) ≠ 1) eq

/-- E.1 charges each occurrence of a witnessed change, including repeated ones. -/
def pathCost (c : StepCost E) {F : E ⥤ ChangeGroupoid C} {n : ℕ}
    (x : GeneralChangePath F n) : ℝ≥0∞ :=
  ∑ i, (c.obj (x.edge i)).as

/-- The two ordered endpoint indices of an E.1 path can coincide at length zero. -/
def position (n : ℕ) : Bool → Fin (n + 1)
  | false => 0
  | true => Fin.last n

/-- The prescribed source and target for the two §8.4 identifications. -/
def fixed (a b : C) : Bool → C
  | false => a
  | true => b

/-- Paths of E.1 retain the full §8.4 comparison groupoid over the two endpoints. -/
abbrev Between (F : E ⥤ ChangeGroupoid C) (a b : C) (n : ℕ) :=
  GeneralFixedPath F n (position n) (fixed a b)

/-- The stationary path of E.1 has both endpoint identifications equal to the identity. -/
def stationary (F : E ⥤ ChangeGroupoid C) (a : C) : Between F a a 0 :=
  generalFixedPathObj F 0 _ _ (generalEmptyPath F ⟨a⟩) (by
    intro j
    cases j <;> exact Iso.refl _)

/-- E.1 permits all length-dependent tests on the complete fixed path. -/
abbrev Conditions (F : E ⥤ ChangeGroupoid C) (a b : C) :=
  ∀ n, Set (Between F a b n)

/-- Costs attained after imposing the intermediate and final conditions of E.1. -/
def costs (c : StepCost E) (F : E ⥤ ChangeGroupoid C) (a b : C)
    (allowed : Conditions F a b) : Set ℝ≥0∞ :=
  {r | ∃ (n : ℕ) (x : Between F a b n), x ∈ allowed n ∧ pathCost c x.fst = r}

/-- The infimum in E.1 ranges over all finite lengths accepted by the conditions. -/
def distance (c : StepCost E) (F : E ⥤ ChangeGroupoid C) (a b : C)
    (allowed : Conditions F a b) : ℝ≥0∞ :=
  sInf (costs c F a b allowed)

namespace Parallel

/-- The change indexed by `n` in the E.1 counterexample has constant value `n`. -/
def arrow (n : ℕ) : Unit ⟶ ℕ := asHom (fun _ => n)

/-- Every parallel arrow of E.1 is a separate permitted one-step change. -/
def rules : Discrete ℕ ⥤ ChangeGroupoid Type :=
  Discrete.functor fun n => change Type (arrow n)

/-- Positive denominators of E.1 are indexed by their predecessors. -/
def fee : StepCost (Discrete ℕ) :=
  Discrete.functor fun n => ⟨(n.succ : ℝ≥0∞)⁻¹⟩

/-- E.1 assigns exactly the positive, finite costs with reciprocal integral denominators. -/
theorem fee_spec (n : ℕ) :
    (fee.obj ⟨n⟩).as = 1 / (n.succ : ℝ≥0∞) ∧
    0 < (fee.obj ⟨n⟩).as ∧ (fee.obj ⟨n⟩).as < ∞ := by
  change (n.succ : ℝ≥0∞)⁻¹ = 1 / (n.succ : ℝ≥0∞) ∧
    0 < (n.succ : ℝ≥0∞)⁻¹ ∧ (n.succ : ℝ≥0∞)⁻¹ < ∞
  exact ⟨(one_div _).symm, ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
    ENNReal.inv_lt_top.mpr (by simp)⟩

/-- Positive and negative checks of the cost range before passing to paths in E.1. -/
theorem fee_infimum :
    sInf (Set.range (fun n : ℕ => (n.succ : ℝ≥0∞)⁻¹)) = 0 ∧
    0 ∉ Set.range (fun n : ℕ => (n.succ : ℝ≥0∞)⁻¹) := by
  constructor
  · by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
    cases n with
    | zero => simp at hn
    | succ m =>
      have hm : (m.succ : ℝ≥0∞)⁻¹ ∈ Set.range (fun n : ℕ => (n.succ : ℝ≥0∞)⁻¹) := ⟨m, rfl⟩
      exact (not_lt_of_ge (sInf_le hm)) hn
  · rintro ⟨m, hm⟩
    exact (fee_spec m).2.1.ne' hm

/-- The path using one prescribed arrow in the counterexample of E.1. -/
def direct (n : ℕ) : Between rules Unit ℕ 1 :=
  generalFixedPathObj rules 1 _ _
    { vertex := fun i => ⟨if i = 0 then Unit else ℕ⟩
      edge := fun _ => ⟨n⟩
      sourceIso := by
        intro i
        rw [Subsingleton.elim i (0 : Fin 1)]
        exact Iso.refl _
      targetIso := by
        intro i
        rw [Subsingleton.elim i (0 : Fin 1)]
        exact Iso.refl _ }
    (by intro j; cases j <;> exact Iso.refl _)

/-- Positive and negative checks of the E.1 conditions on the same actual one-step path. -/
theorem accept_reject :
    1 ∈ costs fee rules Unit ℕ (fun _ => Set.univ) ∧
    1 ∉ costs fee rules Unit ℕ (fun _ => ∅) := by
  constructor
  · refine ⟨1, direct 0, Set.mem_univ _, ?_⟩
    rw [pathCost, Fin.sum_univ_one]
    change (Nat.succ 0 : ℝ≥0∞)⁻¹ = 1
    simp
  · rintro ⟨_, _, hx, _⟩
    exact hx

/-- The prescribed arrows of the E.1 example are distinct even as semantic maps. -/
theorem arrow_injective : Function.Injective arrow := by
  intro m n h
  exact congrArg (fun f : Unit ⟶ ℕ => f ()) h

/-- The E.1 rule set contains infinitely many distinct parallel semantic maps. -/
theorem infinite_arrows : (Set.range arrow).Infinite :=
  Set.infinite_range_of_injective arrow_injective

/-- The E.1 endpoints have no identification. -/
theorem no_iso (i : ℕ ≅ Unit) : False :=
  Nat.zero_ne_one (i.toEquiv.injective (Subsingleton.elim _ _))

/-- Positive and negative checks for the two fixed ends at length zero in E.1. -/
theorem stationary_test :
    Nonempty (Between rules Unit Unit 0) ∧ IsEmpty (Between rules Unit ℕ 0) := by
  refine ⟨⟨stationary rules Unit⟩, ⟨fun x => ?_⟩⟩
  exact no_iso ((generalFixedIdentification x true).symm ≪≫ generalFixedIdentification x false)

/-- Two consecutive edges would provide an impossible isomorphism at the junction. -/
theorem length_eq_one {n : ℕ} (x : Between rules Unit ℕ n) : n = 1 := by
  match n with
  | 0 => exact (stationary_test.2.false x).elim
  | 1 => rfl
  | m + 2 =>
    let i : Fin (m + 2) := ⟨0, Nat.zero_lt_succ _⟩
    let j : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    exact (no_iso (x.fst.targetIso i ≪≫ x.fst.sourceIso j)).elim

/-- The cost set of E.1 is exactly the stated sequence, without a length cutoff. -/
theorem costs_eq_range :
    costs fee rules Unit ℕ (fun _ => Set.univ) =
      Set.range (fun n : ℕ => (n.succ : ℝ≥0∞)⁻¹) := by
  ext r
  constructor
  · rintro ⟨n, x, _, rfl⟩
    obtain rfl := length_eq_one x
    refine ⟨(x.fst.edge 0).as, ?_⟩
    rw [pathCost, Fin.sum_univ_one]
    rfl
  · rintro ⟨n, rfl⟩
    refine ⟨1, direct n, Set.mem_univ _, ?_⟩
    rw [pathCost, Fin.sum_univ_one]
    rfl

/-- The infimum of the permitted costs in E.1 is zero. -/
theorem distance_eq_zero : distance fee rules Unit ℕ (fun _ => Set.univ) = 0 := by
  rw [distance, costs_eq_range]
  exact fee_infimum.1

/-- The E.1 counterexample. Every permitted cost is strictly above the finite infimum. -/
theorem not_attained :
    distance fee rules Unit ℕ (fun _ => Set.univ) ∉ costs fee rules Unit ℕ (fun _ => Set.univ) := by
  rw [distance_eq_zero, costs_eq_range]
  exact fee_infimum.2

/-- In the reverse direction, even the source identification of a nonempty path is impossible. -/
theorem reverse_empty (n : ℕ) : IsEmpty (Between rules ℕ Unit n) := by
  constructor
  intro x
  cases n with
  | zero =>
    exact no_iso ((generalFixedIdentification x false).symm ≪≫ generalFixedIdentification x true)
  | succ m =>
    exact no_iso ((generalFixedIdentification x false).symm ≪≫ x.fst.sourceIso 0)

/-- E.1 also gives the empty infimum for a real endpoint pair with unrestricted tests. -/
theorem reverse_distance : distance fee rules ℕ Unit (fun _ => Set.univ) = ∞ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨n, x, _, _⟩
  exact ((reverse_empty n).false x).elim

end Parallel

variable {F : E ⥤ ChangeGroupoid C} {n : ℕ} {a b : C} {allowed : Conditions F a b}

/-- Read the actual sum in E.1 without unfolding the representation of costs. -/
theorem pathCost_eq_sum (c : StepCost E) (x : GeneralChangePath F n) :
    pathCost c x = ∑ i, (c.obj (x.edge i)).as := rfl

/-- The invariant-function input of E.1 gives exactly the sum of the original charges. -/
theorem pathCost_ofInvariant (c : E → ℝ≥0∞) (h : ∀ ⦃x y : E⦄, (x ≅ y) → c x = c y)
    (x : GeneralChangePath F n) :
    pathCost (ofInvariant c h) x = ∑ i, c (x.edge i) := rfl

/-- Normalize the cost of any length-zero record to zero, regardless of the identifications. -/
@[simp] theorem pathCost_zero (c : StepCost E) (x : GeneralChangePath F 0) :
    pathCost c x = 0 := by
  rw [pathCost_eq_sum, Fin.sum_univ_zero]

/-- Normalize a one-step sum to the original charge of the unique rule. -/
@[simp] theorem pathCost_one (c : StepCost E) (x : GeneralChangePath F 1) :
    pathCost c x = (c.obj (x.edge 0)).as := by
  rw [pathCost_eq_sum, Fin.sum_univ_one]

/-- E.1 comparisons preserve total cost by the comparison on each witnessed rule. -/
theorem pathCost_comparison (c : StepCost E) {x y : GeneralChangePath F n} (γ : x ⟶ y) :
    pathCost c x = pathCost c y := by
  rw [pathCost_eq_sum, pathCost_eq_sum]
  exact Finset.sum_congr rfl fun i _ => comparison_cost c (γ.edge i)

/-- Fixing arbitrary intermediate or endpoint identifications in §8.4 preserves cost invariance. -/
theorem pathCost_fixed_comparison (c : StepCost E) {I : Type v} {pos : I → Fin (n + 1)}
    {values : I → C} {x y : GeneralFixedPath F n pos values} (γ : x ⟶ y) :
    pathCost c x.fst = pathCost c y.fst :=
  pathCost_comparison c γ.fst

/-- Splitting the ordered list of rules into its two §8.4 blocks splits the sum in E.1. -/
theorem pathCost_split (c : StepCost E) {m : ℕ} (x : GeneralChangePath F (n + m)) :
    pathCost c x =
      (∑ i : Fin n, (c.obj (x.edge (Fin.castAdd m i))).as) +
      ∑ j : Fin m, (c.obj (x.edge (Fin.natAdd n j))).as :=
  Fin.sum_univ_add (fun i => (c.obj (x.edge i)).as)

/-- Read the chosen source identification of a path between two endpoints in E.1. -/
def sourceIso (x : Between F a b n) : (x.fst.vertex 0).of ≅ a :=
  generalFixedIdentification x false

/-- Read the chosen target identification of a path between two endpoints in E.1. -/
def targetIso (x : Between F a b n) : (x.fst.vertex (Fin.last n)).of ≅ b :=
  generalFixedIdentification x true

/-- Normalize any vertex of the stationary path to the original realization. -/
@[simp] theorem stationary_vertex (F : E ⥤ ChangeGroupoid C) (a : C) (i : Fin 1) :
    ((stationary F a).fst.vertex i).of = a := rfl

/-- Use a §8.4 evaluation of the entire fixed record for the joint intermediate and
terminal tests. Both the value type and the subset can depend on the length. -/
def evaluated {V : ℕ → Type v} (test : ∀ n, Between F a b n ⥤ Discrete (V n))
    (accept : ∀ n, Set (V n)) : Conditions F a b :=
  fun n => {x | ((test n).obj x).as ∈ accept n}

/-- Recover a complete allowed witness, with its original length and its E.1 cost. -/
theorem mem_costs_iff (c : StepCost E) {r : ℝ≥0∞} :
    r ∈ costs c F a b allowed ↔
      ∃ (m : ℕ) (x : Between F a b m), x ∈ allowed m ∧ pathCost c x.fst = r := Iff.rfl

/-- The E.1 cost set under discrete tests is precisely the image of the actual
`GeneralFixedEvaluatedPath` objects in §8.4. -/
theorem mem_costs_evaluated_iff (c : StepCost E) {V : ℕ → Type v}
    (test : ∀ n, Between F a b n ⥤ Discrete (V n)) (accept : ∀ n, Set (V n)) {r : ℝ≥0∞} :
    r ∈ costs c F a b (evaluated test accept) ↔
      ∃ (m : ℕ) (x : GeneralFixedEvaluatedPath F m (position m) (fixed a b)
        (test m) (accept m)), pathCost c x.fst.fst = r := by
  constructor
  · rintro ⟨m, x, hx, h⟩
    exact ⟨m, generalFixedEvaluatedPathObj F m _ _ (test m) (accept m) x hx, h⟩
  · rintro ⟨m, x, h⟩
    refine ⟨m, x.fst, ?_, h⟩
    change ((test m).obj x.fst).as ∈ accept m
    have ht : ((test m).obj x.fst).as = x.snd.as.val := Discrete.eq_of_hom x.iso.hom
    rw [ht]
    exact x.snd.as.property

/-- Total charge is a discrete evaluation of the actual path with fixed endpoints.
The comparison on the rules supplies its action on morphisms. -/
def costEvaluation (c : StepCost E) (F : E ⥤ ChangeGroupoid C) (a b : C) (n : ℕ) :
    Between F a b n ⥤ Discrete ℝ≥0∞ where
  obj x := ⟨pathCost c x.fst⟩
  map f := Discrete.eqToHom' (pathCost_fixed_comparison c f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A set of allowed charges cuts down the unrestricted costs by intersection. -/
theorem costs_of_evaluation (c : StepCost E) (F : E ⥤ ChangeGroupoid C) (a b : C)
    (U : Set ℝ≥0∞) :
    costs c F a b (evaluated (costEvaluation c F a b) (fun _ => U)) =
      costs c F a b (fun _ => Set.univ) ∩ U := by
  ext r
  constructor
  · rintro ⟨m, x, hx, rfl⟩
    exact ⟨⟨m, x, Set.mem_univ _, rfl⟩, hx⟩
  · rintro ⟨⟨m, x, _, rfl⟩, hx⟩
    exact ⟨m, x, hx, rfl⟩

namespace Parallel

/-- In the parallel family the discrete test selects the same path at
charge one and rules out every path at charge zero. -/
theorem charged_paths :
    1 ∈ costs fee rules Unit ℕ (evaluated (costEvaluation fee rules Unit ℕ) (fun _ => {1})) ∧
    costs fee rules Unit ℕ (evaluated (costEvaluation fee rules Unit ℕ) (fun _ => {0})) = ∅ := by
  rw [costs_of_evaluation, costs_of_evaluation]
  refine ⟨⟨accept_reject.1, rfl⟩, Set.eq_empty_of_forall_notMem ?_⟩
  rintro r ⟨hr, hr0⟩
  rw [Set.mem_singleton_iff] at hr0
  rw [costs_eq_range, hr0] at hr
  exact fee_infimum.2 hr

end Parallel

/-- The defining infimum of E.1, with an arbitrary family of evaluation conditions. -/
theorem distance_eq_sInf (c : StepCost E) (F : E ⥤ ChangeGroupoid C) (a b : C)
    (allowed : Conditions F a b) :
    distance c F a b allowed = sInf (costs c F a b allowed) := rfl

/-- Any allowed path gives an upper bound for the infimum of E.1. -/
theorem distance_le (c : StepCost E) {x : Between F a b n} (hx : x ∈ allowed n) :
    distance c F a b allowed ≤ pathCost c x.fst :=
  sInf_le (show pathCost c x.fst ∈ costs c F a b allowed from ⟨n, x, hx, rfl⟩)

/-- The infimum in E.1 is the greatest lower bound over all lengths and all allowed records. -/
theorem le_distance_iff (c : StepCost E) {r : ℝ≥0∞} :
    r ≤ distance c F a b allowed ↔
      ∀ (m : ℕ) (x : Between F a b m), x ∈ allowed m → r ≤ pathCost c x.fst := by
  constructor
  · exact fun h _ _ hx => h.trans (distance_le c hx)
  · intro h
    apply le_sInf
    rintro _ ⟨m, x, hx, rfl⟩
    exact h m x hx

/-- Strict upper bounds of the E.1 infimum are witnessed by single permitted paths. -/
theorem distance_lt_iff (c : StepCost E) {r : ℝ≥0∞} :
    distance c F a b allowed < r ↔
      ∃ (m : ℕ) (x : Between F a b m), x ∈ allowed m ∧ pathCost c x.fst < r := by
  rw [distance_eq_sInf, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨m, x, hx, rfl⟩, h⟩
    exact ⟨m, x, hx, h⟩
  · rintro ⟨m, x, hx, h⟩
    exact ⟨_, ⟨m, x, hx, rfl⟩, h⟩

/-- E.1 finite-cost optimization applies exactly to pairs admitting some finite-cost path. -/
theorem distance_lt_top_iff (c : StepCost E) :
    distance c F a b allowed < ∞ ↔
      ∃ (m : ℕ) (x : Between F a b m), x ∈ allowed m ∧ pathCost c x.fst < ∞ :=
  distance_lt_iff c

/-- E.1 takes the infimum of the empty cost set to be infinity. -/
theorem distance_eq_top_of_empty (c : StepCost E) (h : costs c F a b allowed = ∅) :
    distance c F a b allowed = ∞ := by
  rw [distance_eq_sInf, h, sInf_empty]

/-- A permitted stationary path attains the least possible cost in E.1. -/
theorem distance_zero_of_stationary (c : StepCost E) {keep : Conditions F a a}
    (h : stationary F a ∈ keep 0) : distance c F a a keep = 0 :=
  bot_unique ((distance_le c h).trans (pathCost_zero c _).le)

end SHIGURE.AdmissiblePathsCosts
