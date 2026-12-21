import Formal.SHIGURE.Part7.FiniteDetermination.GraphFiniteDetermination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Data.Fintype.Perm

/-! # Computing the extension of a finite protocol table (Section 23.1)

## Implementation notes

Theorem 23.1 needs no enumeration of the whole graph or of the states.
Here the additional finite enumerations allow decisions and computation.
The input is a raw table. Testing global connectivity between retained
vertices detects individual nonextendible tables even when j fails to be
injective. For each observed component we search for its unique permutation.
Choosing a vertex in that component could require a noncomputable choice,
because several observed vertices can have the same row. An unobserved
component receives the identity permutation.
-/

universe u v w

namespace SHIGURE.FiniteDetermination.Graph

variable {V : Type u} [Quiver.{v} V] {K : Type w} {F : Finset V}

/-- For a raw table even the pairs connected by paths leaving F must agree
if that particular table is to extend. -/
def ConnectedRows (F : Finset V) (p : F → Equiv.Perm K) : Prop :=
  ∀ a b : F, (undirected V).Reachable a.val b.val → p a = p b

namespace ThreePath

attribute [local instance] path

/-- Positive instance on the actual path in Theorem 23.1. Both ends may swap. -/
theorem connectedRows_swap :
    ConnectedRows ends (fun _ => Equiv.swap false true) := fun _ _ _ => rfl

/-- The path 0 → 1 → 2 connects the two retained vertices outside the chosen set. -/
theorem reachable_ends : (undirected (Fin 3)).Reachable 0 2 := by
  have first : (undirected (Fin 3)).Adj 0 1 := ⟨by decide, Or.inl ⟨⟨rfl⟩⟩⟩
  have last : (undirected (Fin 3)).Adj 1 2 := ⟨by decide, Or.inl ⟨⟨rfl⟩⟩⟩
  exact first.reachable.trans last.reachable

/-- Negative instance on that same path. Its two different rows are coherent
in the induced graph but disagree on the full component. -/
theorem coherent_not_connectedRows :
    ∃ p : ends → Equiv.Perm Bool, Coherent (inclusion ends) p ∧ ¬ ConnectedRows ends p := by
  let p : ends → Equiv.Perm Bool := fun a =>
    if a.val = 0 then Equiv.refl Bool else Equiv.swap false true
  refine ⟨p, coherent_ends p, ?_⟩
  intro hp
  have eq := hp ⟨0, by decide⟩ ⟨2, by decide⟩ reachable_ends
  exact Bool.false_ne_true (Equiv.congr_fun eq false)

end ThreePath

section Decisions

variable [∀ a b : V, Fintype (a ⟶ b)]

/-- Test adjacency by finding a named edge in either orientation. -/
def decidableAdj (V : Type u) [Quiver.{v} V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] : DecidableRel (undirected V).Adj := by
  letI edge : DecidableRel (fun a b : V => Nonempty (a ⟶ b)) :=
    fun _ _ => decidable_of_iff _ Fintype.card_pos_iff
  unfold undirected
  infer_instance

attribute [local instance] decidableAdj

/-- Decide the induced equations by enumerating the actual edge names. -/
def decidableCoherent [Fintype K] [DecidableEq K] (F : Finset V)
    (p : F → Equiv.Perm K) : Decidable (Coherent (inclusion F) p) := by
  unfold Coherent
  infer_instance

attribute [local instance] decidableCoherent

/-- Check the induced-edge equations on the given raw table. -/
def coherentTest [Fintype K] [DecidableEq K] (F : Finset V) (p : F → Equiv.Perm K) : Bool :=
  decide (Coherent (inclusion F) p)

/-- The finite generator test accepts exactly locally coherent tables. -/
theorem coherentTest_iff [Fintype K] [DecidableEq K] (F : Finset V) (p : F → Equiv.Perm K) :
    coherentTest F p = true ↔ Coherent (inclusion F) p := by
  unfold coherentTest
  exact decide_eq_true_iff

variable [DecidableEq V] [Fintype V]

/-- Use finite walk enumeration to decide equality of connected components. -/
def componentDecidableEq {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) [DecidableRel G.Adj] : DecidableEq G.ConnectedComponent :=
  @Quotient.decidableEq _ G.reachableSetoid (inferInstance : DecidableRel G.Reachable)

attribute [local instance] componentDecidableEq

/-- Test the full-component coverage condition of (23.1). -/
def coverageTest (F : Finset V) : Bool := decide (Function.Surjective (componentMap F))

/-- Test the induced connectivity condition of (23.1). -/
def connectivityTest (F : Finset V) : Bool := decide (Function.Injective (componentMap F))

/-- The coverage test decides separation for all K with two distinct elements. -/
theorem coverageTest_iff (σ : VisibleAut V) (K : Type w) [Nontrivial K] (F : Finset V) :
    coverageTest F = true ↔ Separates (read σ K F) :=
  decide_eq_true_iff.trans (separates_iff_surjective σ K F).symm

/-- The connectivity test decides extension of every locally coherent input. -/
theorem connectivityTest_iff (σ : VisibleAut V) (K : Type w) [Nontrivial K] (F : Finset V) :
    connectivityTest F = true ↔ Extends (read σ K F) :=
  decide_eq_true_iff.trans (extends_iff_injective σ K F).symm

/-- Test a particular row assignment by finite walk search in the full graph. -/
def decidableConnectedRows [Fintype K] [DecidableEq K] (F : Finset V)
    (p : F → Equiv.Perm K) : Decidable (ConnectedRows F p) := by
  unfold ConnectedRows
  infer_instance

end Decisions

/-- A permutation on the whole protocol is constant along any undirected connection. -/
theorem Change.perm_reachable {σ : VisibleAut V} (h : Change σ K) {a b : V}
    (hab : (undirected V).Reachable a b) : h.perm a = h.perm b :=
  congrArg (changeEquiv σ K h) (SimpleGraph.ConnectedComponent.sound hab)

/-- Every global reading satisfies the connection test, regardless of the size of the graph. -/
theorem connectedRows_of_extension {σ : VisibleAut V} {p : F → Equiv.Perm K}
    (h : Change σ K) (hh : ∀ a : F, h.perm a.val = p a) : ConnectedRows F p :=
  fun a b hab => (hh a).symm.trans ((h.perm_reachable hab).trans (hh b))

/-- Global consistency implies every retained edge equation, also for self loops. -/
theorem ConnectedRows.coherent {p : F → Equiv.Perm K} (hp : ConnectedRows F p) :
    Coherent (inclusion F) p := by
  intro a b e
  apply hp
  by_cases h : a.val = b.val
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h, Or.inl ⟨e⟩⟩

/-- Under the second criterion of (23.1) the cheaper local check is exact. -/
theorem connectedRows_iff_coherent (p : F → Equiv.Perm K)
    (hi : Function.Injective (componentMap F)) :
    ConnectedRows F p ↔ Coherent (inclusion F) p := by
  refine ⟨ConnectedRows.coherent, fun hp => ?_⟩
  obtain ⟨h, hh⟩ := extends_of_injective (VisibleAut.refl V) K hi ⟨p, hp⟩
  exact connectedRows_of_extension h (fun a => congrFun (congrArg Subtype.val hh) a)

section Algorithm

variable [Fintype K] [DecidableEq K]

attribute [local instance] decidableAdj decidableConnectedRows

/-- Several vertices can witness a hit. They supply a single permutation, so
it suffices to search the finite image of the observed rows. -/
theorem unique_observed_row (p : F → Equiv.Perm K) (hp : ConnectedRows F p)
    (v : V) (hit : ∃ a : F, (undirected V).Reachable a.val v) :
    ∃! q, q ∈ Finset.univ.image p ∧ ∃ a : F, (undirected V).Reachable a.val v ∧ p a = q := by
  obtain ⟨a, ha⟩ := hit
  refine ⟨p a, ⟨Finset.mem_image_of_mem p (Finset.mem_univ a), a, ha, rfl⟩, ?_⟩
  rintro _ ⟨_, b, hb, rfl⟩
  exact hp b a (hb.trans ha.symm)

variable [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [Fintype V]

/-- Compute one extra vertex row. Use the identity on every unseen component. -/
def fill (p : F → Equiv.Perm K) (hp : ConnectedRows F p) (v : V) : Equiv.Perm K :=
  if h : ∃ a : F, (undirected V).Reachable a.val v then
    (Finset.univ.image p).choose
      (fun q => ∃ a : F, (undirected V).Reachable a.val v ∧ p a = q)
      (unique_observed_row p hp v h)
  else Equiv.refl K

/-- The computed row agrees with any observed row on the same component. -/
theorem fill_of_reachable (p : F → Equiv.Perm K) (hp : ConnectedRows F p)
    (v : V) (a : F) (ha : (undirected V).Reachable a.val v) : fill p hp v = p a := by
  have hit : ∃ b : F, (undirected V).Reachable b.val v := ⟨a, ha⟩
  unfold fill
  rw [dif_pos hit]
  obtain ⟨b, hb, eq⟩ := Finset.choose_property
    (fun q => ∃ b : F, (undirected V).Reachable b.val v ∧ p b = q)
    (Finset.univ.image p) (unique_observed_row p hp v hit)
  exact eq.symm.trans (hp b a (hb.trans ha.symm))

/-- Explicit output on an unobserved component. -/
theorem fill_of_unseen (p : F → Equiv.Perm K) (hp : ConnectedRows F p)
    (v : V) (miss : ¬ ∃ a : F, (undirected V).Reachable a.val v) : fill p hp v = Equiv.refl K :=
  dif_neg miss

/-- The computed row is constant on the full component. -/
theorem fill_constant (p : F → Equiv.Perm K) (hp : ConnectedRows F p)
    {u v : V} (huv : (undirected V).Reachable u v) : fill p hp u = fill p hp v := by
  by_cases hit : ∃ a : F, (undirected V).Reachable a.val u
  · obtain ⟨a, ha⟩ := hit
    rw [fill_of_reachable p hp u a ha, fill_of_reachable p hp v a (ha.trans huv)]
  · have miss : ¬ ∃ a : F, (undirected V).Reachable a.val v := by
      rintro ⟨a, ha⟩
      exact hit ⟨a, ha.trans huv.symm⟩
    rw [fill_of_unseen p hp u hit, fill_of_unseen p hp v miss]

/-- Assemble an actual global state permutation covering the requested visible change. -/
def extend (σ : VisibleAut V) (p : F → Equiv.Perm K) (hp : ConnectedRows F p) :
    Change σ K :=
  Change.ofPerm σ (fill p hp) fun e =>
    fill_constant p hp (SimpleGraph.ConnectedComponent.exact
      (component_eq_of_edge (Function.Embedding.refl V) e))

/-- The computed state change uses exactly the computed permutation on every fiber. -/
theorem perm_extend (σ : VisibleAut V) (p : F → Equiv.Perm K) (hp : ConnectedRows F p) (v : V) :
    (extend σ p hp).perm v = fill p hp v := Equiv.ext fun _ => rfl

/-- The successful construction recovers every supplied permutation. -/
theorem extend_perm (σ : VisibleAut V) (p : F → Equiv.Perm K) (hp : ConnectedRows F p) (a : F) :
    (extend σ p hp).perm a.val = p a :=
  (perm_extend σ p hp _).trans (fill_of_reachable p hp a.val a (.refl _))

/-- Check an arbitrary table, possibly inconsistent, and compute a global change on success. -/
def extend? (σ : VisibleAut V) (p : F → Equiv.Perm K) : Option (Change σ K) :=
  if hp : ConnectedRows F p then some (extend σ p hp) else none

/-- Success specifies the output on every observed and unobserved component. -/
theorem extend?_spec (σ : VisibleAut V) (p : F → Equiv.Perm K) {h : Change σ K}
    (hh : extend? σ p = some h) :
    (∀ a : F, h.perm a.val = p a) ∧
      ∀ v, (¬ ∃ a : F, (undirected V).Reachable a.val v) → h.perm v = Equiv.refl K := by
  unfold extend? at hh
  split at hh
  · rename_i hp
    cases Option.some.inj hh
    exact ⟨extend_perm σ p hp, fun v miss =>
      (perm_extend σ p hp _).trans (fill_of_unseen p hp v miss)⟩
  · contradiction

/-- Failure is exact even if the retained graph splits a full component. -/
theorem extend?_none_iff (σ : VisibleAut V) (p : F → Equiv.Perm K) :
    extend? σ p = none ↔ ¬ ∃ h : Change σ K, ∀ a : F, h.perm a.val = p a := by
  constructor
  · rintro hn ⟨h, hh⟩
    rw [extend?, dif_pos (connectedRows_of_extension h hh)] at hn
    contradiction
  · intro no
    exact dif_neg (fun hp => no ⟨extend σ p hp, extend_perm σ p hp⟩)

/-- Under the connectivity criterion it is enough to test the retained edges. -/
theorem extend?_none_iff_local_failure (σ : VisibleAut V) (p : F → Equiv.Perm K)
    (hi : Function.Injective (componentMap F)) :
    extend? σ p = none ↔ coherentTest F p = false := by
  rw [← Bool.not_eq_true, coherentTest_iff, ← connectedRows_iff_coherent p hi]
  unfold extend?
  split <;> simp_all

end Algorithm

/-- The finite input table at one vertex consists of exactly |K|! possibilities. -/
theorem card_perm (K : Type w) [Finite K] : Nat.card (Equiv.Perm K) = (Nat.card K).factorial := by
  classical
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]

/-- Finitely many components suffice for this count, even on an infinite graph. -/
theorem card_change [Finite (undirected V).ConnectedComponent] (σ : VisibleAut V)
    (K : Type w) [Finite K] :
    Nat.card (Change σ K) = (Nat.card K).factorial ^ Nat.card (undirected V).ConnectedComponent := by
  rw [Nat.card_congr (changeEquiv σ K), Nat.card_fun, card_perm]

namespace ThreePath

attribute [local instance] path

/-- The path has at most one named edge for each pair of endpoints. -/
local instance (a b : Fin 3) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift (a.val + 1 = b.val)))

open CategoryTheory

/-- A noninvertible adapter on this very protocol commutes with both named steps. -/
def collapse :
    action (VisibleAut.refl (Fin 3)) Bool ⟶ action (VisibleAut.refl (Fin 3)) Bool where
  state _ _ := false
  step_comm _ _ := rfl
  observe_comm _ _ := rfl

/-- Even a single observed row separates this legitimate adapter from every
reversible change. The component theorem is about the latter class. -/
theorem collapse_not_reversible :
    ¬ ∃ h : Change (VisibleAut.refl (Fin 3)) Bool,
      ∀ x, (read (VisibleAut.refl (Fin 3)) Bool {1} h).val
        ⟨1, Finset.mem_singleton_self _⟩ x = collapse.state 1 x := by
  rintro ⟨h, hh⟩
  exact Bool.false_ne_true ((h.perm 1).injective ((hh false).trans (hh true).symm))

/-- The program accepts equal end rows even on a noninjective component map. -/
theorem accept_ends (σ : VisibleAut (Fin 3)) :
    ∃ h : Change σ Bool, extend? σ (F := ends) (fun _ => Equiv.swap false true) = some h ∧
      ∀ v, h.perm v = Equiv.swap false true := by
  refine ⟨extend σ _ connectedRows_swap, dif_pos connectedRows_swap, ?_⟩
  intro v
  have same := perm_eq_middle σ (extend σ _ connectedRows_swap) v
  exact same.trans ((perm_eq_middle σ _ 0).symm.trans
    (extend_perm σ _ connectedRows_swap ⟨0, by decide⟩))

/-- The same program rejects a locally coherent input whose rows conflict. -/
theorem reject_ends (σ : VisibleAut (Fin 3)) :
    ∃ p : ends → Equiv.Perm Bool, coherentTest ends p = true ∧ extend? σ p = none := by
  obtain ⟨p, localRows, bad⟩ := coherent_not_connectedRows
  exact ⟨p, (coherentTest_iff ends p).mpr localRows, dif_neg bad⟩

end ThreePath

namespace Sessions

/-- Two copies of a named transition, one in each session. -/
def graph : Quiver (Bool × Bool) :=
  ⟨fun a b => PLift (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true)⟩

attribute [local instance] graph

/-- Renaming the sessions exchanges the two transitions. -/
def exchange : VisibleAut (Bool × Bool) where
  vertex := (Equiv.swap false true).prodCongr (Equiv.refl Bool)
  edge := fun {_ _} =>
    { toFun := fun e => ⟨congrArg (Equiv.swap false true) e.down.1, e.down.2⟩
      invFun := fun e => ⟨(Equiv.swap false true).injective e.down.1, e.down.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Both endpoints in the same session have the same permutation. -/
theorem same {σ : VisibleAut (Bool × Bool)} (h : Change σ K) (s i : Bool) :
    h.perm (s, false) = h.perm (s, i) := by
  cases i
  · rfl
  · exact h.perm_edge ⟨rfl, rfl, rfl⟩

/-- Every visible symmetry gives independent choices on the two session labels. -/
def classify (σ : VisibleAut (Bool × Bool)) (K : Type w) :
    Change σ K ≃ (Bool → Equiv.Perm K) where
  toFun h s := h.perm (s, false)
  invFun p := Change.ofPerm σ (fun a => p a.1) (fun e => congrArg p e.down.1)
  left_inv h := Change.ext_perm fun a => by
    refine Eq.trans ?_ (same h a.1 a.2)
    exact Equiv.ext fun _ => rfl
  right_inv _ := funext fun _ => Equiv.ext fun _ => rfl

/-- There are four changes over each fixed visible map on a two-element fiber. -/
theorem four_changes (σ : VisibleAut (Bool × Bool)) : Nat.card (Change σ Bool) = 4 := by
  rw [Nat.card_congr (classify σ Bool), Nat.card_fun, card_perm, Nat.card_eq_fintype_card]
  decide

/-- With all operation squares forgotten independent choices at four vertices
would give sixteen raw tables for the same fixed visible map. -/
theorem sixteen_raw_tables : Nat.card (Bool × Bool → Equiv.Perm Bool) = 16 := by
  rw [Nat.card_fun, card_perm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- Reading one source and the other target suffices, although their set is
not invariant under visible exchange. -/
def chosen : Finset (Bool × Bool) := {(false, false), (true, true)}

/-- A retained source is renamed to a vertex outside the reading set. -/
theorem exchange_outside :
    (false, false) ∈ chosen ∧ exchange.vertex (false, false) ∉ chosen := by decide

/-- The reading over this nontrivial visible map is still bijective. -/
theorem determining_exchange (K : Type w) : Determining (read exchange K chosen) := by
  have retained (s : Bool) : (s, s) ∈ chosen := by cases s <;> decide
  constructor
  · intro h g eq
    apply (classify exchange K).injective
    funext s
    exact (same h s s).trans ((congrFun (congrArg Subtype.val eq) ⟨(s,s), retained s⟩).trans
      (same g s s).symm)
  · intro t
    let p := fun s => t.val ⟨(s, s), retained s⟩
    refine ⟨(classify exchange K).symm p, Subtype.ext (funext fun a => ?_)⟩
    have diag : ∀ a : chosen, a.val = (a.val.1, a.val.1) := by decide
    exact Eq.trans (b := p a.val.1) (Equiv.ext fun _ => rfl)
      (congrArg t.val (Subtype.ext (diag a).symm))

end Sessions

end SHIGURE.FiniteDetermination.Graph
