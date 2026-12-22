import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathDecomposition
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathVariables

/-! # Local relations and fees on the original timed variables (Theorem E.6)

## Implementation notes

Each source or target check has three variables. Each fixed identification
has two. One cost summand uses a single rule variable. Additional conditions
may have any finite support as determined by the input. A stopping test that
reads the whole tuple is also included by `globalTest`. In particular the
construction requires no prior analysis of which paths are legal or optimal.
These local terms discharge the hypotheses of the general decoding theorem.
-/

namespace SHIGURE.TimedPaths.Alphabet

open CategoryTheory Finset SimpleGraph Slot SHIGURE.Observation SHIGURE.TreeOptimization
  SHIGURE.FiniteDetermination.Search

universe w wh e eh j l q b

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} [DecidableEq J] (A : Alphabet W E) (S T : E ⥤ W) {n : ℕ}
    (fixed : J → W) (pos : J → Fin (n + 1))

/-- Source typing depends only on the incoming state, the rule and its incidence. -/
def sourceTerm (i : Fin n) : TreeOptimization.Term (A.Domain S T fixed (n := n)) :=
  TreeOptimization.Term.relation {vertex i.castSucc, step i, src i} fun u =>
    let a := u ⟨src i, by simp⟩
    decide (a.1 = u ⟨vertex i.castSucc, by simp⟩ ∧ a.2.1 = u ⟨step i, by simp⟩)

/-- Target typing depends only on the outgoing state, the rule and its incidence. -/
def targetTerm (i : Fin n) : TreeOptimization.Term (A.Domain S T fixed (n := n)) :=
  TreeOptimization.Term.relation {vertex i.succ, step i, tgt i} fun u =>
    let a := u ⟨tgt i, by simp⟩
    decide (a.1 = u ⟨vertex i.succ, by simp⟩ ∧ a.2.1 = u ⟨step i, by simp⟩)

/-- Pin typing uses the chosen identification and the state at its own position. -/
def pinTerm (k : J) : TreeOptimization.Term (A.Domain S T fixed (n := n)) :=
  TreeOptimization.Term.relation {vertex (pos k), pin k} fun u =>
    decide ((u ⟨pin k, by simp⟩).1 = u ⟨vertex (pos k), by simp⟩)

/-- One elementary charge is supported on the primitive record at its own time. -/
def priceTerm (c : E → ℚ≥0) (i : Fin n) : TreeOptimization.Term (A.Domain S T fixed (n := n)) :=
  TreeOptimization.Term.price {step i} fun u => c (A.rules.values.get (u ⟨step i, by simp⟩))

/-- Each relation and each indexed step charge occurs at a separate site. -/
abbrev Factor (n : ℕ) (J : Type j) (L : Type l) (Q : Type q) :=
  Fin n ⊕ Fin n ⊕ J ⊕ L ⊕ (Fin n × Q)

variable {L : Type l} {Q : Type q} (F : L → TreeOptimization.Term (A.Domain S T fixed (n := n)))
    (c : Q → E → ℚ≥0)

/-- Add the original local tests to the tag checks and the indexed costs. -/
def terms : Factor n J L Q → TreeOptimization.Term (A.Domain S T fixed (n := n))
  | .inl i => A.sourceTerm S T fixed i
  | .inr (.inl i) => A.targetTerm S T fixed i
  | .inr (.inr (.inl k)) => A.pinTerm S T fixed pos k
  | .inr (.inr (.inr (.inl d))) => TreeOptimization.Term.relation (F d).support (F d).test
  | .inr (.inr (.inr (.inr p))) => A.priceTerm S T fixed (c p.2) p.1

variable [Fintype J]

/-- The tag relations have exactly the meaning required by the decoder.
Other supplied tests keep their original supports and truth values. -/
theorem terms_test (u : A.Assignment S T fixed n) :
    (∀ d, (A.terms S T fixed pos F c d).test
      (onSet u (A.terms S T fixed pos F c d).support) = true) ↔
    A.checkTags S T fixed pos u = true ∧
      ∀ d, (F d).test (onSet u (F d).support) = true := by
  rw [checkTags_iff]
  simp only [Sum.forall]
  constructor
  · rintro ⟨ha, hb, hp, hf, _⟩
    exact ⟨⟨fun i => of_decide_eq_true (ha i), fun i => of_decide_eq_true (hb i),
      fun k => of_decide_eq_true (hp k)⟩, hf⟩
  · rintro ⟨⟨ha, hb, hp⟩, hf⟩
    exact ⟨fun i => decide_eq_true (ha i), fun i => decide_eq_true (hb i),
      fun k => decide_eq_true (hp k), hf, fun _ => rfl⟩

variable {P : PathTable S T n pos fixed → Prop}

/-- Compiling any additional stopping procedure on the entire finite tuple.
When the condition has smaller supports they can be used directly in `terms`. -/
def globalTest (s : Scan P) (_ : Unit) : TreeOptimization.Term (A.Domain S T fixed (n := n)) :=
  TreeOptimization.Term.relation univ fun u =>
    match A.decode S T fixed pos (fun k => u ⟨k, mem_univ k⟩) with
    | none => false
    | some z => decide (s.failures z = [])

omit [DecidableEq J] in
/-- The one global relation reflects the supplied stopping test exactly. -/
theorem globalTest_iff (s : Scan P) (u : A.Assignment S T fixed n) (z : PathTable S T n pos fixed)
    (h : A.decode S T fixed pos u = some z) :
    (∀ d, (A.globalTest S T fixed pos s d).test
      (onSet u (A.globalTest S T fixed pos s d).support) = true) ↔ P z := by
  simp [globalTest, TreeOptimization.Term.relation_test, onSet_apply, h, s.correct]

variable (s : Scan P)
    (ok : ∀ u z, A.decode S T fixed pos u = some z →
      ((∀ d, (F d).test (onSet u (F d).support) = true) ↔ P z))

include ok in
/-- The complete list of finite relations accepts precisely the legal primitive tuples. -/
theorem terms_iff (u : A.Assignment S T fixed n) :
    (∀ d, (A.terms S T fixed pos F c d).test
      (onSet u (A.terms S T fixed pos F c d).support) = true) ↔
      ∃ z, A.decode S T fixed pos u = some z ∧ P z := by
  rw [terms_test, ← decode_some_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, h⟩
    exact ⟨z, hz, (ok u z hz).mp h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨⟨z, hz⟩, (ok u z hz).mpr h⟩

variable [Fintype L] [Fintype Q]

/-- Summing the fees reads each component of each rule once, at the selected time. -/
theorem terms_charge (u : A.Assignment S T fixed n) (z : PathTable S T n pos fixed)
    (h : A.decode S T fixed pos u = some z) :
    charge (A.terms S T fixed pos F c) u = PathTable.cost c z := by
  simp only [charge_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, terms, sourceTerm,
    targetTerm, pinTerm, TreeOptimization.Term.relation_fee, priceTerm,
    TreeOptimization.Term.price_fee, onSet_apply, sum_const_zero, zero_add, PathTable.cost_eq_sum,
    A.decode_step S T fixed pos u z h]

variable {V : Type b} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (r : V) (B : V → Finset (Slot n J))
    (hr : ∀ k, (G.induce {t | k ∈ B t}).Connected)
    (site : Factor n J L Q → V)
    (hs : ∀ d, (A.terms S T fixed pos F c d).support ⊆ B (site d))
    (pins : Enumeration J)

include ok

/-- Theorem E.6 on the explicit time variables, for every tree and supported placement. -/
theorem local_value :
    (optimize (A.terms S T fixed pos F c) hG r B hr site hs).1 =
      (PathTable.search pins A.states A.rules A.arrows s c).1 :=
  Decomposition.value_eq (PathTable.enumerate S T n pos fixed pins A.states A.rules A.arrows)
    s (PathTable.cost c) (A.terms S T fixed pos F c) (A.decode S T fixed pos)
    (fun z _ => A.decode_cover S T fixed pos z) (A.terms_iff S T fixed pos F c ok)
    (A.terms_charge S T fixed pos F c) hG r B hr site hs

/-- Every retained tuple can be decoded from the local minimizers and conversely. -/
theorem local_objects (z : PathTable S T n pos fixed) :
    (∃ u ∈ (optimize (A.terms S T fixed pos F c) hG r B hr site hs).2,
      A.decode S T fixed pos u = some z) ↔
      z ∈ (PathTable.search pins A.states A.rules A.arrows s c).2 :=
  Decomposition.decoded_iff (PathTable.enumerate S T n pos fixed pins A.states A.rules A.arrows)
    s (PathTable.cost c) (A.terms S T fixed pos F c) (A.decode S T fixed pos)
    (fun y _ => A.decode_cover S T fixed pos y) (A.terms_iff S T fixed pos F c ok)
    (A.terms_charge S T fixed pos F c) hG r B hr site hs z

/-- The reverse direction holds at each individual assignment, even when several
consistent choices of indices decode to the same primitive path tuple. -/
theorem mem_local_iff (u : A.Assignment S T fixed n) :
    u ∈ (optimize (A.terms S T fixed pos F c) hG r B hr site hs).2 ↔
      ∃ z, A.decode S T fixed pos u = some z ∧ z ∈ (PathTable.search pins A.states
        A.rules A.arrows s c).2 := by
  rw [mem_optimize_iff, mem_admissible_iff, A.terms_iff S T fixed pos F c ok,
    A.local_value S T fixed pos F c s ok hG r B hr site hs pins]
  constructor
  · rintro ⟨⟨z, hz, hp⟩, he⟩
    rw [A.terms_charge S T fixed pos F c u z hz] at he
    exact ⟨z, hz, (mem_solveScan_iff _ _ _ z).mpr ⟨hp, he⟩⟩
  · rintro ⟨z, hz, hm⟩
    obtain ⟨hp, he⟩ := (mem_solveScan_iff _ _ _ z).mp hm
    rw [A.terms_charge S T fixed pos F c u z hz]
    exact ⟨⟨z, hz, hp⟩, he⟩

end SHIGURE.TimedPaths.Alphabet
