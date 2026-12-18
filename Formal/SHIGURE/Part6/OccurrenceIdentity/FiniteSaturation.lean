/-! # Finite derivations for Proposition 17.3

## Implementation notes

A ground rule retains its label (the reason for identifying two occurrences)
and the input pairs needed by that reason. Only conclusions and premises need
decidable equality. A set of conclusions alone would lose the derivation.

Each round partitions the remaining rules in one pass. It records the first
reason for each new conclusion, in order, and retries only blocked rules.
The number of input rules bounds the number of productive rounds, even if the
ambient type of facts is infinite. The closure proof checks this bound.
-/

namespace SHIGURE.Occurrence

universe u v

/-- A single possible inference of Proposition 17.3. An empty premise list
covers requests, reflexivity and pairs of nullary output records. -/
@[ext] structure Rule (α : Type u) (L : Type v) where
  /-- Origin of the inference, retained for inspection. -/
  label : L
  /-- Earlier identifications required by this inference. -/
  premises : List α
  /-- Identification justified by the rule. -/
  conclusion : α

namespace Rule

variable {α : Type u} {L : Type v} [DecidableEq α]

/-- Test for a previous conclusion without comparing the labels. -/
private def seen (done : List (Rule α L)) (a : α) : Bool :=
  done.any fun r => r.conclusion == a

/-- A rule can be removed from the work list when it is redundant or enabled. -/
private def ready (done : List (Rule α L)) (r : Rule α L) : Bool :=
  seen done r.conclusion || r.premises.all (seen done)

/-- Keep just the earliest justification of a conclusion. -/
private def record (done : List (Rule α L)) (r : Rule α L) : List (Rule α L) :=
  if seen done r.conclusion then done else done ++ [r]

/-- Perform at most one round per input rule. A stalled round terminates immediately. -/
private def run : Nat → List (Rule α L) → List (Rule α L) → List (Rule α L)
  | 0, done, _ => done
  | n + 1, done, todo =>
    let (batch, rest) := todo.partition (ready done)
    if batch.isEmpty then done else run n (batch.foldl record done) rest

/-- The chronological list of inferences for Proposition 17.3, starting with no facts. -/
def trace (rules : List (Rule α L)) : List (Rule α L) :=
  run rules.length [] rules

/-- Specification of the conclusion lookup used by both tests in a round. -/
private theorem seen_iff {done : List (Rule α L)} {a : α} :
    seen done a = true ↔ a ∈ done.map conclusion := by
  simp only [seen, List.any_eq_true, beq_iff_eq, List.mem_map]

/-- The work list test compares only facts, as permitted by Proposition 17.3. -/
private theorem ready_iff {done : List (Rule α L)} {r : Rule α L} :
    ready done r = true ↔ r.conclusion ∈ done.map conclusion ∨
      ∀ a ∈ r.premises, a ∈ done.map conclusion := by
  simp only [ready, Bool.or_eq_true, List.all_eq_true, seen_iff]

/-- Recording a batch retains all previous conclusions and covers every rule in the batch. -/
private theorem fold_cover (batch done : List (Rule α L)) :
    done.map conclusion ⊆ (batch.foldl record done).map conclusion ∧
    batch.map conclusion ⊆ (batch.foldl record done).map conclusion := by
  induction batch generalizing done with
  | nil => exact ⟨List.Subset.refl _, List.nil_subset _⟩
  | cons r rs ih =>
    rw [List.foldl_cons, List.map_cons]
    obtain ⟨hold, htail⟩ := ih (record done r)
    refine ⟨List.Subset.trans ?_ hold, List.cons_subset.mpr ⟨hold ?_, htail⟩⟩
    · unfold record
      split
      · exact List.Subset.refl _
      · exact List.map_subset _ (List.subset_append_left _ _)
    · unfold record
      split
      · exact seen_iff.mp (by assumption)
      · exact List.mem_map_of_mem List.mem_concat_self

/-- A predicate preserved by every justified new step is preserved by a whole round. -/
private theorem fold_preserves (rules : List (Rule α L)) {P : List (Rule α L) → Prop}
    (step : ∀ done r, P done → r ∈ rules → r.conclusion ∉ done.map conclusion →
      (∀ a ∈ r.premises, a ∈ done.map conclusion) → P (done ++ [r]))
    (batch done : List (Rule α L)) (base : P done)
    (hb : ∀ r ∈ batch, r ∈ rules ∧ ready done r = true) :
    P (batch.foldl record done) := by
  induction batch generalizing done with
  | nil => exact base
  | cons r rs ih =>
    obtain ⟨hr, hready⟩ := hb r List.mem_cons_self
    rw [List.foldl_cons]
    apply ih
    · unfold record
      split
      · exact base
      · rename_i h
        have hn := mt seen_iff.mpr h
        exact step done r base hr hn ((ready_iff.mp hready).resolve_left hn)
    · intro s hs
      obtain ⟨hsr, hen⟩ := hb s (List.mem_cons_of_mem _ hs)
      have hsub : done.map conclusion ⊆ (record done r).map conclusion :=
        (fold_cover [r] done).1
      exact ⟨hsr, ready_iff.mpr ((ready_iff.mp hen).imp (fun h => hsub h)
        (fun h a ha => hsub (h a ha)))⟩

/-- Induction over a computed derivation. The rules are the finite input of
Proposition 17.3. A new step can use only facts obtained strictly earlier. -/
theorem trace_induction (rules : List (Rule α L)) {P : List (Rule α L) → Prop}
    (base : P []) (step : ∀ done r, P done → r ∈ rules →
      r.conclusion ∉ done.map conclusion → (∀ a ∈ r.premises, a ∈ done.map conclusion) →
      P (done ++ [r])) : P (trace rules) := by
  suffices ∀ n done todo, P done → todo ⊆ rules → P (run n done todo) from
    this rules.length [] rules base (List.Subset.refl _)
  intro n
  induction n with
  | zero => exact fun _ _ h _ => h
  | succ n ih =>
    intro done todo h ht
    simp only [run, List.partition_eq_filter_filter]
    split
    · exact h
    · apply ih
      · apply fold_preserves rules step _ _ h
        intro r hr
        obtain ⟨hm, he⟩ := List.mem_filter.mp hr
        exact ⟨ht hm, he⟩
      · exact fun _ hr => ht (List.mem_filter.mp hr).1

/-- Each occurrence of a step in the returned list has an input label and
a fully justified prefix, as required for backtracking in Proposition 17.3. -/
theorem trace_step (rules : List (Rule α L)) {pre post : List (Rule α L)} {r : Rule α L}
    (h : trace rules = pre ++ r :: post) :
    r ∈ rules ∧ ∀ a ∈ r.premises, a ∈ pre.map conclusion := by
  revert pre post r
  apply trace_induction rules (P := fun xs => ∀ {pre post : List (Rule α L)} {r},
    xs = pre ++ r :: post →
    r ∈ rules ∧ ∀ a ∈ r.premises, a ∈ pre.map conclusion)
  · intro pre post r he
    cases (List.nil_eq_append_iff.mp he).2
  · intro done s ih hs _ hp pre post r he
    by_cases hempty : post = []
    · subst post
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp he
      exact ⟨hs, hp⟩
    · obtain ⟨mid, hpost⟩ := List.getLast?_eq_some_iff.mp
        (List.getLast?_eq_some_getLast hempty)
      rw [hpost, ← List.cons_append, ← List.append_assoc] at he
      exact ih (List.append_singleton_inj.mp he).1

/-- Rules in a derivation come from the supplied finite system, including their labels. -/
theorem trace_subset (rules : List (Rule α L)) : trace rules ⊆ rules := by
  apply trace_induction rules (P := fun xs => xs ⊆ rules) (List.nil_subset _)
  intro done r ih hr _ _
  exact List.append_subset.mpr ⟨ih, List.cons_subset.mpr ⟨hr, List.nil_subset _⟩⟩

/-- Each derived fact has a unique position to inspect when tracing a conflict. -/
theorem trace_nodup (rules : List (Rule α L)) : ((trace rules).map conclusion).Nodup := by
  apply trace_induction rules (P := fun xs => (xs.map conclusion).Nodup) List.nodup_nil
  intro done r ih _ hf _
  rw [List.map_append, List.map_singleton]
  refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy he
  exact hf ((he.trans (List.mem_singleton.mp hy)) ▸ hx)

/-- Soundness in every predicate closed under the input rules. Proposition 17.3
uses this induction with each functional upper bound on the requested pairs. -/
theorem trace_least (rules : List (Rule α L)) {P : α → Prop}
    (h : ∀ r ∈ rules, (∀ a ∈ r.premises, P a) → P r.conclusion)
    {a : α} (ha : a ∈ (trace rules).map conclusion) : P a := by
  revert a
  apply trace_induction rules (P := fun xs => ∀ {a}, a ∈ xs.map conclusion → P a)
  · intro a hmem
    exact False.elim (List.not_mem_nil hmem)
  · intro done r ih hr _ hp a hmem
    rw [List.map_append, List.map_singleton] at hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact ih hm
    · rw [List.mem_singleton.mp hm]
      exact h r hr fun b hb => ih (hp b hb)

/-- A nonempty batch strictly decreases the number of rules still to be examined. -/
private theorem rest_shorter {todo done : List (Rule α L)}
    (h : ¬(todo.filter (ready done)).isEmpty = true) :
    (todo.filter (not ∘ ready done)).length < todo.length := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr h)
  obtain ⟨hm, he⟩ := List.mem_filter.mp hr
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r, hm, by simp [he]⟩

/-- With one round available per remaining rule, all old facts persist and
every rule whose premises hold at termination has its conclusion recorded. -/
private theorem run_closed (n : Nat) (done todo : List (Rule α L)) (hn : todo.length ≤ n) :
    done.map conclusion ⊆ (run n done todo).map conclusion ∧
    ∀ r ∈ todo, (∀ a ∈ r.premises, a ∈ (run n done todo).map conclusion) →
      r.conclusion ∈ (run n done todo).map conclusion := by
  induction n generalizing done todo with
  | zero =>
    have ht := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    subst todo
    exact ⟨List.Subset.refl _, fun _ hr => False.elim (List.not_mem_nil hr)⟩
  | succ n ih =>
    simp only [run, List.partition_eq_filter_filter]
    split
    · rename_i h
      refine ⟨List.Subset.refl _, ?_⟩
      intro r hr hp
      have hm : r ∈ todo.filter (ready done) :=
        List.mem_filter.mpr ⟨hr, ready_iff.mpr (.inr hp)⟩
      rw [List.isEmpty_iff.mp h] at hm
      exact False.elim (List.not_mem_nil hm)
    · rename_i h
      obtain ⟨hold, hnew⟩ := fold_cover (todo.filter (ready done)) done
      obtain ⟨hkeep, hrest⟩ := ih ((todo.filter (ready done)).foldl record done) _
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (rest_shorter h) hn))
      refine ⟨List.Subset.trans hold hkeep, ?_⟩
      intro r hr hp
      by_cases he : ready done r = true
      · exact hkeep (hnew (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, he⟩)))
      · exact hrest r (List.mem_filter.mpr ⟨hr, by simp [he]⟩) hp

/-- Completeness of the finite calculation in Proposition 17.3. The bound
on rounds is computed from the rules, with no saturation assumption. -/
theorem trace_closed (rules : List (Rule α L)) {r : Rule α L} (hr : r ∈ rules)
    (h : ∀ a ∈ r.premises, a ∈ (trace rules).map conclusion) :
    r.conclusion ∈ (trace rules).map conclusion :=
  (run_closed rules.length [] rules (Nat.le_refl _)).2 r hr h

end Rule

end SHIGURE.Occurrence
