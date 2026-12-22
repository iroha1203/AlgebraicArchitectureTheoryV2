import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathTables

/-! # Independent finite variables for the time-indexed tables of Theorem E.6

## Implementation notes

Each state and each rule is named by a position in its primitive traversal.
Incidence variables retain their two type indices and an index in the appropriate
comparison traversal. A fixed identification retains its source index, since the
external state at that pin is prescribed. Checking equality of these indices is
enough to type every incidence. The resulting domains are finite and decidable
without an equality test on arbitrary semantic states or on witnessed rules.

Positions can repeat a value. Decoding is a surjection onto the original tables.
The equivalence `PathTable.tupleEquiv` handles the fields themselves without any
choice of names. Choosing positions in the proof has no role in the algorithm.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.Observation SHIGURE.TreeOptimization

universe w wh e eh j

/-- Time slots, in order by kind: vertices, rules, sources, targets and fixed pins. -/
abbrev Slot (n : ℕ) (J : Type j) := Fin (n + 1) ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ J

namespace Slot

variable {n : ℕ} {J : Type j}

/-- The state at a time, including both ends. -/
abbrev vertex (i : Fin (n + 1)) : Slot n J := .inl i

/-- The witnessed rule in a time interval. -/
abbrev step (i : Fin n) : Slot n J := .inr (.inl i)

/-- The source incidence of a rule. -/
abbrev src (i : Fin n) : Slot n J := .inr (.inr (.inl i))

/-- The target incidence of a rule. -/
abbrev tgt (i : Fin n) : Slot n J := .inr (.inr (.inr (.inl i)))

/-- The identification at a designated time. -/
abbrev pin (k : J) : Slot n J := .inr (.inr (.inr (.inr k)))

end Slot

/-- Primitive traversals before the time variables and their constraints are formed. -/
structure Alphabet (W : Type w) [Groupoid.{wh} W] (E : Type e) where
  /-- Every state on the specified carriers. -/
  states : Enumeration W
  /-- Every rule record with its witnesses. -/
  rules : Enumeration E
  /-- Every allowed comparison with given endpoints. -/
  arrows : ∀ u v : W, Enumeration (u ⟶ v)

namespace Alphabet

open Slot

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} (A : Alphabet W E) (S T : E ⥤ W) {n : ℕ}

/-- The indexed source comparison remembers the two indices that determine its type. -/
abbrev Source :=
  Σ i : Index A.states, Σ r : Index A.rules,
    Index (A.arrows (A.states.values.get i) (S.obj (A.rules.values.get r)))

/-- The corresponding target comparison, pointing towards the next vertex. -/
abbrev Target :=
  Σ i : Index A.states, Σ r : Index A.rules,
    Index (A.arrows (T.obj (A.rules.values.get r)) (A.states.values.get i))

/-- An identification with a prescribed state needs only one variable endpoint. -/
abbrev Fixed (a : W) :=
  Σ i : Index A.states, Index (A.arrows (A.states.values.get i) a)

variable (fixed : J → W)

/-- Independent finite domains together with the computable instances for the optimizer. -/
def domains : Slot n J → Σ X : Type, Fintype X × DecidableEq X
  | .inl _ => ⟨Index A.states, inferInstance, inferInstance⟩
  | .inr (.inl _) => ⟨Index A.rules, inferInstance, inferInstance⟩
  | .inr (.inr (.inl _)) => ⟨A.Source S, inferInstance, inferInstance⟩
  | .inr (.inr (.inr (.inl _))) => ⟨A.Target T, inferInstance, inferInstance⟩
  | .inr (.inr (.inr (.inr k))) => ⟨A.Fixed (fixed k), inferInstance, inferInstance⟩

/-- The independent finite value domain of each variable. -/
def Domain (k : Slot n J) : Type := (A.domains S T fixed k).1

/-- The time slot has a finite traversal, including when it has no possible value. -/
instance domainFintype (k : Slot n J) : Fintype (A.Domain S T fixed k) :=
  (A.domains S T fixed k).2.1

/-- Equality of independent slot values is decidable on the finite indices. -/
instance domainDecidableEq (k : Slot n J) : DecidableEq (A.Domain S T fixed k) :=
  (A.domains S T fixed k).2.2

/-- A raw row of all independent variables, before checking the tags. -/
abbrev Assignment (n : ℕ) := ∀ k : Slot n J, A.Domain S T fixed k

/-- Fill all variables from the separately chosen names, including the tags. -/
def assign (v : Fin (n + 1) → Index A.states) (r : Fin n → Index A.rules)
    (a : ∀ i : Fin n, Index
      (A.arrows (A.states.values.get (v i.castSucc)) (S.obj (A.rules.values.get (r i)))))
    (b : ∀ i : Fin n, Index
      (A.arrows (T.obj (A.rules.values.get (r i))) (A.states.values.get (v i.succ))))
    (pos : J → Fin (n + 1))
    (p : ∀ k, Index (A.arrows (A.states.values.get (v (pos k))) (fixed k))) :
    A.Assignment S T fixed n
  | .inl i => v i
  | .inr (.inl i) => r i
  | .inr (.inr (.inl i)) => ⟨v i.castSucc, r i, a i⟩
  | .inr (.inr (.inr (.inl i))) => ⟨v i.succ, r i, b i⟩
  | .inr (.inr (.inr (.inr k))) => ⟨v (pos k), p k⟩

/-- Read a source identification after checking its two tags. -/
def readSource (a : A.Source S) (i : Index A.states) (r : Index A.rules)
    (h : a.1 = i ∧ a.2.1 = r) :
    A.states.values.get i ⟶ S.obj (A.rules.values.get r) := by
  rw [← h.1, ← h.2]
  exact (A.arrows _ _).values.get a.2.2

/-- Read a target identification after checking its two tags. -/
def readTarget (a : A.Target T) (i : Index A.states) (r : Index A.rules)
    (h : a.1 = i ∧ a.2.1 = r) :
    T.obj (A.rules.values.get r) ⟶ A.states.values.get i := by
  rw [← h.1, ← h.2]
  exact (A.arrows _ _).values.get a.2.2

/-- Read a fixed identification after checking its one variable tag. -/
def readPin (w : W) (a : A.Fixed w) (i : Index A.states) (h : a.1 = i) :
    A.states.values.get i ⟶ w := by
  subst i
  exact (A.arrows _ _).values.get a.2

variable [Fintype J] (pos : J → Fin (n + 1))

/-- The independent variables are checked only against their incident names. -/
def checkTags (u : A.Assignment S T fixed n) : Bool :=
  decide ((∀ i : Fin n, (u (src i)).1 = u (vertex i.castSucc) ∧
      (u (src i)).2.1 = u (step i)) ∧
    (∀ i : Fin n, (u (tgt i)).1 = u (vertex i.succ) ∧ (u (tgt i)).2.1 = u (step i)) ∧
    ∀ k : J, (u (pin k)).1 = u (vertex (pos k)))

/-- Exact meaning of the finite tag test. -/
theorem checkTags_iff (u : A.Assignment S T fixed n) :
    A.checkTags S T fixed pos u = true ↔
    (∀ i : Fin n, (u (src i)).1 = u (vertex i.castSucc) ∧ (u (src i)).2.1 = u (step i)) ∧
    (∀ i : Fin n, (u (tgt i)).1 = u (vertex i.succ) ∧ (u (tgt i)).2.1 = u (step i)) ∧
    ∀ k : J, (u (pin k)).1 = u (vertex (pos k)) := decide_eq_true_iff

/-- Reject incompatible indices. Otherwise recover every field of the primitive table. -/
def decode (u : A.Assignment S T fixed n) : Option (PathTable S T n pos fixed) :=
  if h : A.checkTags S T fixed pos u = true then
    let ok := (A.checkTags_iff S T fixed pos u).mp h
    some ⟨fun i => A.states.values.get (u (vertex i)),
      fun i => A.rules.values.get (u (step i)),
      fun i => A.readSource S (u (src i)) _ _ (ok.1 i),
      fun i => A.readTarget T (u (tgt i)) _ _ (ok.2.1 i),
      fun k => A.readPin (fixed k) (u (pin k)) _ (ok.2.2 k)⟩
  else none

/-- Mismatched tags are the sole reason for failure of the partial decoder. -/
theorem decode_some_iff (u : A.Assignment S T fixed n) :
    (∃ z, A.decode S T fixed pos u = some z) ↔ A.checkTags S T fixed pos u = true := by
  unfold decode
  split <;> simp [*]

/-- The rule at each time is exactly the one named by the corresponding slot. -/
theorem decode_step (u : A.Assignment S T fixed n) (z : PathTable S T n pos fixed)
    (h : A.decode S T fixed pos u = some z) (i : Fin n) :
    z.step i = A.rules.values.get (u (step i)) := by
  unfold decode at h
  split at h
  · cases Option.some.inj h
    rfl
  · contradiction

/-- Each genuine tuple has a consistent raw assignment, even at zero length, with
repeated fixed positions or with repetitions in any of the traversals. -/
theorem decode_cover (z : PathTable S T n pos fixed) :
    ∃ u, A.decode S T fixed pos u = some z := by
  rcases z with ⟨v, r, a, b, p⟩
  obtain ⟨v', hv⟩ := Classical.skolem.mp fun i => index_surjective A.states (v i)
  obtain ⟨r', hr⟩ := Classical.skolem.mp fun i => index_surjective A.rules (r i)
  have ev : (fun i => A.states.values.get (v' i)) = v := funext hv
  have er : (fun i => A.rules.values.get (r' i)) = r := funext hr
  subst v r
  obtain ⟨a', ha⟩ := Classical.skolem.mp fun i => index_surjective (A.arrows _ _) (a i)
  obtain ⟨b', hb⟩ := Classical.skolem.mp fun i => index_surjective (A.arrows _ _) (b i)
  obtain ⟨p', hp⟩ := Classical.skolem.mp fun k => index_surjective (A.arrows _ _) (p k)
  have ea : (fun i => (A.arrows _ _).values.get (a' i)) = a := funext ha
  have eb : (fun i => (A.arrows _ _).values.get (b' i)) = b := funext hb
  have ep : (fun k => (A.arrows _ _).values.get (p' k)) = p := funext hp
  subst a b p
  let u := A.assign S T fixed v' r' a' b' pos p'
  have ok : A.checkTags S T fixed pos u = true :=
    (A.checkTags_iff S T fixed pos u).mpr
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  exact ⟨u, by rw [decode, dif_pos ok]; rfl⟩

end Alphabet

end SHIGURE.TimedPaths
