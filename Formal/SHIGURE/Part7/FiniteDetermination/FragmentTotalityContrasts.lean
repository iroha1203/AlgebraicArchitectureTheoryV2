import Formal.SHIGURE.Part1.ValueFragmentExamples
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStage
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol
import Formal.SHIGURE.Part7.FiniteDetermination.CountableSyntaxLimits
import Mathlib.Algebra.Group.Support
import Mathlib.Data.Finset.Prod

/-! # Three contrasts between finite and global readings (Section 23.2)

## Implementation notes

The affine protocol uses the actual finite-fragment arrows of Chapter 13.
A compatible family is a sequence of such arrows whose successive drops
agree. Their terminal coordinates produce an infinite arrow on the original
carriers. The two-point protocol allows independent
permutations. Finally the finite graph squares test only membership, so
their limit can lack a value even when each square extends separately.

Starting with a sequence of terminal coordinates would leave a separate
comparison with the finite-fragment morphisms of Chapter 13. Comparing
successive restrictions as arrows keeps all inputs in scope, so the inverse
laws verify recovery of the given maps on every state and parameter.
-/

universe u

namespace SHIGURE.FiniteDetermination

open CategoryTheory Reconstruction

namespace Affine

open SemanticChanges.AffineProtocol CountableTower

variable {R : Type u} [CommRing R] {a : ℕ → R}

/-- Compatibility means equality of the whole finite arrows after restricting
to the previous stage, including their actions at all inputs. -/
def Compatible (f : ∀ n, Protocol.Stage a n) : Prop :=
  ∀ n, Protocol.drop (f (n+1)) = f n

/-- At zero right hand side the zero terminal coordinates give compatible arrows. -/
theorem compatible_zero (R : Type u) [CommRing R] :
    Compatible (a := fun _ => (0 : R))
      (fun n => (Protocol.terminal (fun _ => (0 : R)) n).symm 0) := by
  intro n
  apply (Protocol.terminal _ n).injective
  rw [Protocol.transition, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_zero, add_zero]

/-- For alternating integer data the very same choice fails on the first restriction. -/
theorem not_compatible_alternating :
    ¬ Compatible (a := alternating) (fun n => (Protocol.terminal alternating n).symm 0) := by
  intro h
  have eq := congrArg (Protocol.terminal alternating 0) (h 0)
  rw [Protocol.transition, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    mul_zero, zero_add] at eq
  exact one_ne_zero (show (1 : ℤ) = 0 from eq)

/-- Each finite stage has arrows with any prescribed last coordinate over any coefficient ring. -/
theorem stage_solution (a : ℕ → R) (n : ℕ) (t : R) :
    ∃ f : Protocol.Stage a n, Protocol.terminal a n f = t :=
  (Protocol.terminal a n).surjective t

/-- A compatible sequence of native arrows, with no global arrow in the definition. -/
abbrev Family (a : ℕ → R) := {f : ∀ n, Protocol.Stage a n // Compatible f}

/-- The terminal coordinates obey the original equation c_n - 2 c_{n+1} = a_n. -/
noncomputable def points (f : Family a) : Protocol.Points a :=
  ⟨fun n => Protocol.terminal a n (f.val n), fun n => by
    change Protocol.terminal a n (f.val n) - 2 * Protocol.terminal a (n+1) (f.val (n+1)) = a n
    rw [← f.property n, Protocol.transition, add_comm, add_sub_cancel_right]⟩

/-- The restrictions of an actual change agree as whole arrows on every consecutive overlap. -/
theorem compatible_restrictions (h : fixedModel R (fun _ => 0) ⟶ fixedModel R a) :
    Compatible (a := a) (fun n => FiniteFragment.restrictHom n h) := by
  intro n
  apply (Protocol.terminal a n).injective
  rw [Protocol.transition, Protocol.restrict_terminal, Protocol.restrict_terminal, add_comm]
  exact (sub_eq_iff_eq_add.mp ((Protocol.arrows a h).property n)).symm

/-- Theorem 13.2 specialized to this protocol, with the original restriction maps as projections. -/
noncomputable def allStages (a : ℕ → R) :
    (fixedModel R (fun _ => 0) ⟶ fixedModel R a) ≃ Family a where
  toFun h := ⟨fun n => FiniteFragment.restrictHom n h, compatible_restrictions h⟩
  invFun f := (Protocol.arrows a).symm (points f)
  left_inv h := by
    apply (Protocol.arrows a).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (funext (Protocol.restrict_terminal h))
  right_inv f := by
    apply Subtype.ext
    funext n
    apply (Protocol.terminal a n).injective
    rw [Protocol.restrict_terminal, Equiv.apply_symm_apply]
    rfl

/-- Assembly recovers the given action at every input of each retained sort. -/
theorem allStages_state (f : Family a) (n : ℕ) (i : Fin (n+1)) (x : R) :
    stateValue ((allStages a).symm f) i.val x = FiniteFragment.stateValue (f.val n) i x := by
  rw [← FiniteFragment.restrictHom_state n _ i x]
  exact congrArg (fun g : Family a => FiniteFragment.stateValue (g.val n) i x)
    ((allStages a).apply_symm_apply f)

/-- Compatibility alone is equivalent to the existence of exactly one global
change having each of these native restrictions. -/
theorem compatible_iff_existsUnique (f : ∀ n, Protocol.Stage a n) :
    Compatible f ↔ ∃! h : fixedModel R (fun _ => 0) ⟶ fixedModel R a,
      ∀ n, FiniteFragment.restrictHom n h = f n := by
  constructor
  · intro hf
    let t : Family a := ⟨f, hf⟩
    have eq := (allStages a).apply_symm_apply t
    refine ⟨(allStages a).symm t, fun n => congrArg (fun g : Family a => g.val n) eq, ?_⟩
    intro h hh
    apply (allStages a).injective
    rw [eq]
    exact Subtype.ext (funext hh)
  · rintro ⟨h, hh, _⟩
    have eq : (fun n => FiniteFragment.restrictHom n h) = f := funext hh
    rw [← eq]
    exact compatible_restrictions h

/-- The class of the specified right hand side is the obstruction to choosing compatible arrows. -/
theorem family_iff_class_zero (a : ℕ → R) :
    Nonempty (Family a) ↔ (Submodule.Quotient.mk a : LimOne (doubling R)) = 0 :=
  (allStages a).symm.nonempty_congr.trans (protocol_nonempty_iff a)

/-- Every alternating stage is solvable over ℤ. The prescribed nonzero class in
the derived limit rules out both a compatible family and a global change. -/
theorem alternating_obstruction :
    (∀ n, Nonempty (Protocol.Stage alternating n)) ∧
    (Submodule.Quotient.mk alternating : LimOne (doubling ℤ)) ≠ 0 ∧
    ¬ Nonempty (Family alternating) ∧
    ¬ Nonempty (fixedModel ℤ (fun _ => 0) ⟶ fixedModel ℤ alternating) :=
  ⟨fun n => ⟨(Protocol.terminal alternating n).symm 0⟩, alternating_class_ne_zero,
    fun h => alternating_class_ne_zero ((family_iff_class_zero alternating).mp h),
    no_alternating_arrow⟩

end Affine

namespace TwoPoint

attribute [local instance] graph

/-- The two-point protocol as a Part 1 action with no generator names. -/
abbrev starAction := Graph.action (Graph.VisibleAut.refl ℕ) Bool

/-- Observation-preserving permutations form exactly the automorphism group of
the native protocol action. Products are checked on the actual state maps. -/
def nativeEquiv : AutVert ≃* CategoryTheory.Aut starAction where
  toEquiv := changeEquiv.trans (Graph.changeEquivActionIso (Graph.VisibleAut.refl ℕ) Bool)
  map_mul' p q := by
    apply CategoryTheory.Aut.ext
    apply Protocol.Action.hom_ext
    intro n b
    exact Equiv.congr_fun (congrFun (productEquiv.map_mul p q) n) b

/-- The native and total-state presentations read the same internal output. -/
theorem nativeEquiv_state (p : AutVert) (n : ℕ) (b : Bool) :
    (nativeEquiv p).hom.state n b = (p.val (n, b)).2 := rfl

/-- No countable domain represents all automorphisms in the native presentation. -/
theorem native_not_surjective {D : Sort u} [Countable D]
    (decode : D → CategoryTheory.Aut starAction) : ¬ Function.Surjective decode :=
  fun h => countable_not_surjective (nativeEquiv.symm ∘ decode)
    (nativeEquiv.symm.surjective.comp h)

/-- The classification in Boolean coordinates, read at the internal state zero. -/
def sequenceEquiv : AutVert ≃ (ℕ → Bool) where
  toFun p n := (p.val (n, false)).2
  invFun s := coordinates.symm (Multiplicative.ofAdd fun n => bit (s n))
  left_inv p := coordinates.symm_apply_apply p
  right_inv s := by
    funext n
    apply bit.injective
    rw [← coordinates_apply, coordinates.apply_symm_apply]
    rfl

/-- All Boolean restrictions together give exactly the vertex-fixing changes. -/
def allBooleanTables : AutVert ≃ Tables (fun _ : ℕ => Bool) :=
  sequenceEquiv.trans (Tables.equiv _)

/-- The correspondence reads the actual state change at every retained vertex. -/
theorem allBooleanTables_entry (p : AutVert) (F : Finset ℕ) (i : ℕ) (hi : i ∈ F) :
    (allBooleanTables p).entry F i hi = (p.val (i, false)).2 := rfl

/-- Every compatible Boolean family has a unique global automorphism giving its entries. -/
theorem recover_boolean (t : Tables (fun _ : ℕ => Bool)) :
    ∃! p : AutVert, ∀ (F : Finset ℕ) i (hi : i ∈ F), (p.val (i, false)).2 = t.entry F i hi := by
  have eq := allBooleanTables.apply_symm_apply t
  refine ⟨allBooleanTables.symm t, ?_, ?_⟩
  · intro F i hi
    exact congrArg (fun r : Tables (fun _ : ℕ => Bool) => r.entry F i hi) eq
  · intro p hp
    apply allBooleanTables.injective
    rw [eq]
    exact Tables.ext (fun i => hp {i} i (Finset.mem_singleton_self i))

/-- A compatible family of complete finite readings also recovers every automorphism. -/
def allRowTables : AutVert ≃ Graph.AllReadings ℕ Bool :=
  changeEquiv.trans (Graph.allReadingsEquiv _ _)

/-- The full-reading comparison uses Theorem 23.1 on the original protocol. -/
theorem allRowTables_entry (p : AutVert) (F : Finset ℕ) (i : F) :
    (allRowTables p).val.entry F i.val i.property =
      (Graph.read (Graph.VisibleAut.refl ℕ) Bool F (changeEquiv p)).val i := rfl

/-- Proposition 23.6, even compatible families of whole finite readings form an uncountable set. -/
theorem uncountable_families : Uncountable (Graph.AllReadings ℕ Bool) := by
  letI := uncountable
  exact allRowTables.injective.uncountable

/-- The same conclusion for the Boolean table formulation of Section 23.2. -/
theorem uncountable_boolean : Uncountable (Tables (fun _ : ℕ => Bool)) := by
  letI := uncountable
  exact allBooleanTables.injective.uncountable

/-- An arbitrary missed vertex can be flipped while preserving every observed permutation. -/
theorem outside_flip {F : Finset ℕ} {n : ℕ} (hn : n ∉ F) :
    flips {n} ≠ 1 ∧
    Graph.read (Graph.VisibleAut.refl ℕ) Bool F (changeEquiv (flips {n})) =
      Graph.read (Graph.VisibleAut.refl ℕ) Bool F (changeEquiv 1) := by
  constructor
  · intro h
    have eq := flips_of_mem {n} n rfl false
    rw [h] at eq
    exact Bool.false_ne_true (congrArg Prod.snd eq)
  · apply Subtype.ext
    funext i
    apply Equiv.ext
    intro b
    have hi : i.val ∉ ({n} : Set ℕ) := fun eq => hn ((Set.mem_singleton_iff.mp eq) ▸ i.property)
    exact congrArg Prod.snd (flips_of_notMem {n} i.val hi b)

/-- Every single finite set of vertices fails separation, even on complete rows. -/
theorem no_separation (F : Finset ℕ) :
    ¬ Separates (Graph.read (Graph.VisibleAut.refl ℕ) Bool F) := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset F
  obtain ⟨ne, eq⟩ := outside_flip hn
  exact fun h => ne (changeEquiv.injective (h eq))

/-- Even though separation always fails, each finite assignment of whole
permutations has a global extension. -/
theorem every_table_extends (F : Finset ℕ) :
    Extends (Graph.read (Graph.VisibleAut.refl ℕ) Bool F) := by
  intro t
  let p : ℕ → Equiv.Perm Bool := fun n =>
    if h : n ∈ F then t.val ⟨n, h⟩ else Equiv.refl Bool
  refine ⟨changeEquiv (productEquiv.symm p), Subtype.ext (funext fun i => ?_)⟩
  change productEquiv (productEquiv.symm p) i.val = t.val i
  rw [productEquiv.apply_symm_apply]
  exact dif_pos i.property

/-- There can be no single finite determining set. -/
theorem no_determining :
    ¬ ∃ F : Finset ℕ, Determining (Graph.read (Graph.VisibleAut.refl ℕ) Bool F) := by
  rintro ⟨F, h⟩
  exact no_separation F h.1

/-- The precise component obstruction of Theorem 23.1 on X_*. -/
theorem infinite_components : Infinite (Graph.undirected ℕ).ConnectedComponent :=
  ⟨fun h => no_determining ((Graph.exists_determining_iff (Graph.VisibleAut.refl ℕ) Bool).mpr h)⟩

end TwoPoint

namespace Squares

open ValueFragment.GraphFailure

/-- One unary operation on the original carrier ℕ. -/
abbrev Carrier : Unit → Type := fun _ => ℕ

/-- Graph slots of Construction 22.1 for that single map. -/
abbrev Slot := GraphSlot Carrier Carrier

/-- The Part 1 finite grid query as a slot in Construction 22.1. -/
def slot {n : ℕ} (q : Grid n) : Slot := ⟨(), q.1.val, q.2.val⟩

/-- The square of all queries with both coordinates between zero and n. -/
def square (n : ℕ) : Finset Slot := Finset.univ.image (slot (n := n))

/-- Both positive and negative graph answers are retained in the square. -/
theorem slot_mem {n : ℕ} (q : Grid n) : slot q ∈ square n :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Every finite collection of graph queries is contained in one such square. -/
theorem cofinal (F : Finset Slot) : ∃ n, F ⊆ square n := by
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range
    (F.image fun a => max a.2.1 a.2.2)
  refine ⟨n, ?_⟩
  rintro ⟨⟨⟩, i, j⟩ h
  have hmax : max i j < n := Finset.mem_range.mp (hn (Finset.mem_image_of_mem _ h))
  have hi := lt_of_le_of_lt (le_max_left i j) hmax
  have hj := lt_of_le_of_lt (le_max_right i j) hmax
  exact slot_mem (n := n) (⟨i, Nat.lt_succ_of_lt hi⟩, ⟨j, Nat.lt_succ_of_lt hj⟩)

/-- The compatible family records exactly the positive diagonal, including
all finite restrictions beyond the cofinal system of squares. -/
def raw : Tables (fun _ : Slot => Prop) :=
  Tables.read fun a => 0 < a.2.1 ∧ a.2.2 = a.2.1

/-- The assembled graph is functional wherever it is defined. -/
theorem right_unique :
    Relator.RightUnique (fun i j : ℕ => raw.value ⟨(), i, j⟩) := by
  intro _ _ _ h g
  exact h.2.trans g.2.symm

/-- No value of the operation at zero occurs in any finite fragment. -/
theorem missing_zero (j : ℕ) : ¬ raw.value ⟨(), 0, j⟩ := fun h => Nat.lt_irrefl 0 h.1

/-- On the finite squares these are exactly the Part 1 tables of Example 3.10. -/
theorem square_iff (n : ℕ) (q : Grid n) :
    raw.entry (square n) (slot q) (slot_mem q) ↔ table n q = true := by
  change 0 < q.1.val ∧ q.2.val = q.1.val ↔ decide (0 < q.1.val ∧ q.2.val = q.1.val) = true
  exact decide_eq_true_iff.symm

/-- Restriction to every smaller square preserves the entire table of answers. -/
theorem compatible {m n : ℕ} (h : m ≤ n) (q : Grid m) :
    raw.entry (square m) (slot q) (slot_mem q) ↔ restrict h (table n) q = true := by
  rw [restrict_table]
  exact square_iff m q

/-- The total witness of Section 23.2, with the prescribed output n + 1 at zero. -/
theorem stage_map (n : ℕ) :
    stageMap n 0 = n + 1 ∧ (∀ i : ℕ, 0 < i → stageMap n i = i) ∧
    ∀ q : Grid n, raw.entry (square n) (slot q) (slot_mem q) ↔
      stageMap n q.1.val = q.2.val := by
  refine ⟨stageMap_zero n, stageMap_pos n, fun q => ?_⟩
  rw [square_iff, ← observe_stageMap n, observe_true_iff]

/-- Every finite table is realized by a genuine total graph table on the same carrier. -/
theorem finite_realization (F : Finset Slot) :
    ∃ t : MapTable Carrier Carrier, ∀ a (h : a ∈ F), t.tables.entry F a h = raw.entry F a h := by
  obtain ⟨n, cover⟩ := cofinal F
  let t := MapTable.read (X := Carrier) (Y := Carrier) (fun _ => stageMap n)
  refine ⟨t, fun a h => ?_⟩
  have hs := cover h
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
  exact propext ((stage_map n).2.2 q).symm

/-- Omitting the existence condition in Construction 22.1 would accept this family. -/
theorem not_total : ¬ GraphPresentation.IsTotal (fun i j : ℕ => raw.value ⟨(), i, j⟩) := by
  intro h
  obtain ⟨j, hj⟩ := h.2 0
  exact missing_zero j hj

/-- Construction 22.1 excludes the compatible family on precisely the totality condition. -/
theorem no_map_table : ¬ ∃ t : MapTable Carrier Carrier, t.tables = raw := by
  rintro ⟨t, ht⟩
  have total := t.total ()
  rw [ht] at total
  exact not_total total

/-- Even agreement just on the cofinal squares would give a forbidden global operation. -/
theorem no_square_realization :
    ¬ ∃ t : MapTable Carrier Carrier, ∀ (n : ℕ) (q : Grid n),
      t.graph () q.1.val q.2.val ↔ raw.entry (square n) (slot q) (slot_mem q) := by
  rintro ⟨t, h⟩
  apply no_global
  refine ⟨t.apply (), fun n => funext fun q => Bool.eq_iff_iff.mpr ?_⟩
  rw [observe_true_iff, ← t.graph_iff, h n q, square_iff]

end Squares

namespace Support

open ValueFragment.SupportFailure

/-- A compatible family of binary sequences taking value one on every retained input. -/
def ones : Tables (fun _ : ℕ => Bool) := Tables.read fun _ => true

/-- Every finite subtable comes from a sequence of finite support, via the actual prefix model. -/
theorem finite_realization (F : Finset ℕ) :
    ∃ f : FiniteSequence, ∀ i (hi : i ∈ F), f.val i = ones.entry F i hi := by
  obtain ⟨n, cover⟩ := Finset.exists_nat_subset_range F
  refine ⟨extend (allTrue n), fun i hi => ?_⟩
  exact congrFun (observe_extend (allTrue n))
    ⟨i, Nat.lt_succ_of_lt (Finset.mem_range.mp (cover hi))⟩

/-- In contrast, every simultaneous realization has infinite support. -/
theorem infinite_support (f : ℕ → Bool)
    (h : ∀ (F : Finset ℕ) i (hi : i ∈ F), f i = ones.entry F i hi) :
    Set.Infinite {i | f i = true} := by
  intro finite
  apply no_finite_support_global
  exact ⟨⟨f, finite⟩, fun _ => funext fun i => h {i.val} i.val (Finset.mem_singleton_self _)⟩

/-- The Boolean coding also realizes each finite table by field elements of
finite support. -/
theorem numeric_finite_realization (F : Finset ℕ) :
    ∃ f : ℕ → ZMod 2, (Function.support f).Finite ∧
      ∀ i (hi : i ∈ F), f i = TwoPoint.bit (ones.entry F i hi) := by
  obtain ⟨f, hf⟩ := finite_realization F
  refine ⟨fun i => TwoPoint.bit (f.val i), f.property.subset ?_, fun i hi =>
    congrArg TwoPoint.bit (hf i hi)⟩
  intro i h
  change f.val i = true
  change TwoPoint.bit (f.val i) ≠ 0 at h
  cases hi : f.val i
  · exact (h (congrArg TwoPoint.bit hi)).elim
  · rfl

/-- As an ordinary sequence of elements of the two-element field, the assembled
values give the constant sequence one with support all of ℕ. -/
theorem numeric_support :
    (∀ i, TwoPoint.bit (ones.value i) = 1) ∧
      Set.Infinite (Function.support fun i => TwoPoint.bit (ones.value i)) := by
  refine ⟨fun _ => rfl, fun finite => Set.infinite_univ (finite.subset ?_)⟩
  exact fun _ _ => one_ne_zero

end Support

end SHIGURE.FiniteDetermination
