import Formal.SHIGURE.Part6.PartialPresentations.EntryTest
import Formal.SHIGURE.Part6.PartialPresentations.FiniteWorld
import Formal.SHIGURE.Part6.PartialPresentations.RecordFamily
import Formal.SHIGURE.Part6.PartialPresentations.SlotSupport

/-! # Deciding sufficiency by pairs of completions (Theorem 18.12)

## Implementation notes

Filter the worlds of Theorem 18.3 (1) once, retaining evidence that each
survivor belongs to the completion family. This lets the output depend on
that membership. A list traversal tolerates repeats and avoids deciding
equality of entire worlds. Two nested traversals avoid allocating a product
table. Only selected slot values and the two outputs need comparison during
the pair test. The universal test also works for an empty list.
-/

namespace SHIGURE.Observation

universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v} {Z : Type w}

/-- Enumerate all completions in Theorem 18.3 (1) from a pointwise structural
test. Membership in the subtype certifies soundness and `complete` gives coverage. -/
def Presentation.completions (P : Presentation F) (d : F.FiniteData)
    (test : DecidablePred (· ∈ P.Comp)) : Enumeration ↥P.Comp :=
  let rows := d.worlds.values.filter fun x => @decide _ (test x)
  have valid : ∀ x ∈ rows, x ∈ P.Comp :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  ⟨rows.attachWith (· ∈ P.Comp) valid, fun x =>
    (List.mem_attachWith valid x).mpr (List.mem_filter.mpr
      ⟨d.worlds.complete x.val, decide_eq_true x.property⟩)⟩

/-- Specialize the enumeration of Theorem 18.3 (1) to finitely many records.
The finite carrier data supply all equality tests required by the records. -/
def Family.completions (D : Family F ι) (s : Finset ι) (d : F.FiniteData)
    (bg : DecidablePred (· ∈ D.background)) : Enumeration ↥(D.select s).Comp :=
  letI := d.carrierEq
  (D.select s).completions d fun x =>
    letI := bg x
    letI : ∀ i, Decidable (Entry.Matches x (D.entry i)) :=
      fun i => Entry.decideMatches x (D.entry i)
    decidable_of_iff _ (D.mem_select s x).symm

/-- Theorem 18.12. Coverage of the list makes the finite pair test equivalent
to sufficiency on the full family, even if some completions occur repeatedly. -/
theorem sufficient_iff_forall_mem {P : Presentation F} (e : Enumeration ↥P.Comp)
    (p : ↥P.Comp → Z) (J : Finset F.Slot) :
    Sufficient p (J : Set F.Slot) ↔
      ∀ a ∈ e.values, ∀ b ∈ e.values, (∀ i ∈ J, a.val.slot i = b.val.slot i) → p a = p b := by
  rw [sufficient_iff]
  exact ⟨fun h a _ b _ => h a b, fun h a b => h a (e.complete a) b (e.complete b)⟩

/-- Theorem 18.12 for the finite tables of Theorem 18.3 (1). Decidable
background membership and equality of slot values and outputs make each
step effective. The result proves sufficiency or supplies its refutation. -/
def Family.decideSufficient (D : Family F ι) (s : Finset ι) (d : F.FiniteData)
    (bg : DecidablePred (· ∈ D.background)) [∀ i, DecidableEq (F.Value i)] [DecidableEq Z]
    (p : ↥(D.select s).Comp → Z) (J : Finset F.Slot) :
    Decidable (Sufficient p (J : Set F.Slot)) :=
  let e := D.completions s d bg
  decidable_of_iff _ (sufficient_iff_forall_mem e p J).symm

end SHIGURE.Observation
