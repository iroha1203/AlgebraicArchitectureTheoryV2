import Formal.SHIGURE.Part6.ObservationRevision.ConflictSearch
import Formal.SHIGURE.Part6.ObservationRevision.SupportSearch
import Formal.SHIGURE.Part6.PartialPresentations.SlotTable

/-! # Searching finite completion tables (Theorem 19.9 and Proposition 19.12)

## Implementation notes

Use the complete world traversal of Theorem 18.3 (1) and filter each selection
by testing its records in a single world. Traversing lists avoids equality
tests on worlds or on source-local names. For support we share the filtered
table between the consistency and formula tests. A universal test alone would
accept the empty table for either target, contrary to Definition 18.4.
-/

namespace SHIGURE.Observation

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}

/-- The table of Theorem 18.3 (1) contains a row exactly when a completion
exists. Coverage supplies the reverse implication even for an empty frame. -/
private def decideTableNonempty {S : Set (World F)} (t : Enumeration ↥S) :
    Decidable S.Nonempty :=
  decidable_of_iff (∃ _ ∈ t.values, True)
    ⟨fun ⟨x, _, _⟩ => ⟨x.val, x.property⟩, fun ⟨x, hx⟩ =>
      ⟨⟨x, hx⟩, t.complete _, trivial⟩⟩

namespace Sources
variable (D : Sources F ι) (d : F.FiniteData) (bg : DecidablePred (· ∈ D.background))

/-- Supply the joint consistency decisions of Theorem 19.9 from the finite
data and decidable background of Theorem 18.3 (1). Each selected source
contributes all its records, including repeated prescriptions. -/
def tableTest (s : Finset ι) : Decidable (D.join s).Comp.Nonempty :=
  letI := d.carrierEq
  decideTableNonempty ((D.join s).completions d fun x =>
    letI : Decidable (x ∈ D.background) := bg x
    letI : ∀ e, Decidable (Entry.Matches x e) := Entry.decideMatches x
    decidable_of_iff (x ∈ D.background ∧ ∀ i ∈ s, ∀ e ∈ D.entries i, Entry.Matches x e)
      (D.mem_join s x).symm)

/-- Theorem 19.9 for finite tables. A complete enumeration with decidable
source equality lets the deletion search find exactly the minimal conflicts. -/
theorem mem_table_conflicts_iff [DecidableEq ι] (e : Enumeration ι) (s : Finset ι) :
    s ∈ D.conflicts e (D.tableTest d bg) ↔
      Minimal (fun J : Set ι => ¬ (D.join J).Comp.Nonempty) (s : Set ι) :=
  D.mem_conflicts e (D.tableTest d bg) s

end Sources

namespace Candidates
variable (A : Candidates F ι) (p : World F → Prop) (v : Bool)
  (d : F.FiniteData) (trusted : DecidablePred (· ∈ A.trusted.Comp)) (hp : DecidablePred p)

/-- The pointwise test in Proposition 19.12. Table coverage permits checking
the specified definite value on just the listed rows. -/
private def decideTableTarget {S : Set (World F)} (t : Enumeration ↥S) :
    Decidable (∀ x ∈ S, (target v).Allows (p x)) :=
  letI : ∀ x : ↥S, Decidable ((target v).Allows (p x.val)) := fun x => by
    cases v
    · exact @instDecidableNot _ (hp x.val)
    · exact hp x.val
  decidable_of_iff (∀ x ∈ t.values, (target v).Allows (p x.val))
    ⟨fun h x hx => h ⟨x, hx⟩ (t.complete _), fun h x _ => h x.val x.property⟩

/-- Proposition 19.12 for the finite data of Theorem 18.3 (1). Given
pointwise tests for the trusted presentation and formula, decide support
without assuming joint consistency of the candidates. -/
def tableTest : A.Test p v := fun s =>
  letI := d.carrierEq
  let rows := (A.select s).completions d fun x =>
    letI : Decidable (x ∈ A.trusted.Comp) := trusted x
    letI : ∀ i, Decidable (Entry.Matches x (A.entry i)) :=
      fun i => Entry.decideMatches x (A.entry i)
    decidable_of_iff (x ∈ A.trusted.Comp ∧ ∀ i ∈ s, Entry.Matches x (A.entry i))
      (A.mem_select s x).symm
  letI := decideTableNonempty rows
  letI := decideTableTarget p v hp rows
  decidable_of_iff _ (A.supports_iff p v s).symm

/-- Proposition 19.12. Enumerating the finite candidate indices with
decidable equality and testing the tables yields all and only minimal supports. -/
theorem mem_table_supports_iff [DecidableEq ι] (e : Enumeration ι) (s : Finset ι) :
    s ∈ A.supports p v e (A.tableTest p v d trusted hp) ↔
      Minimal (A.Supports p v) (s : Set ι) :=
  A.mem_supports p v e (A.tableTest p v d trusted hp) s

end Candidates
end SHIGURE.Observation
