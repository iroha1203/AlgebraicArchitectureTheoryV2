import Formal.SHIGURE.Part7.LocalReconstruction.SheafLogic
import Formal.SHIGURE.Part7.LocalReconstruction.SheafMixedTables

/-! # Testing section transports and local membership (Theorem 22.2a)

## Implementation notes

Use the category of small types with the trivial topology. The test arrow
from the empty type to the singleton detects a family of total graphs
that is not natural. It also distinguishes a table supported on inhabited
tests from a genuine subobject of the constant Boolean sheaf. Changing
the topology alone makes empty covering sieves available.
-/

namespace SHIGURE.Reconstruction.SheafTables.Examples

open CategoryTheory Opposite

noncomputable section

/-- Two constant sections with their honest restrictions. -/
abbrev sections : (Type 0)ᵒᵖ ⥤ Type 0 :=
  (CategoryTheory.Functor.const _).obj Bool

/-- The bottom topology imposes no additional gluing obstruction. -/
def bits : Sheaf (⊥ : GrothendieckTopology (Type 0)) (Type 0) :=
  ⟨sections, (isSheaf_iff_isSheaf_of_type _ _).mpr Presieve.isSheaf_bot⟩

/-- The opposite of the unique map from the empty test to the singleton. -/
def restriction : op Unit ⟶ op Empty := (↾(fun _ : Empty => ()) : Empty ⟶ Unit).op

/-- A constant output graph on every individual arrow, including identities. -/
def collapse : TransportTable sections.obj := MapTable.read fun _ _ => false

/-- The identity graphs extend to a transport certificate. The collapsing graphs cannot. -/
theorem transport_pair :
    (∃ d : Transport sections.obj, d.table = (Transport.read sections).table) ∧
    ¬ ∃ d : Transport sections.obj, d.table = collapse := by
  refine ⟨⟨Transport.read sections, rfl⟩, ?_⟩
  rintro ⟨d, hd⟩
  have h := d.unit (op Unit) true
  rw [hd, collapse, MapTable.apply_read] at h
  exact Bool.false_ne_true h

/-- The same sheaf can act as both endpoints of this family of total functions. -/
def varying : MapTable bits.val.obj bits.val.obj := by
  classical
  exact MapTable.read fun U _ => if Nonempty U.unop then true else false

/-- Even when every graph is total, the empty-to-singleton arrow can violate naturality. -/
theorem naturality_pair :
    (∃ d : SheafGraph bits bits, d.val = (SheafGraph.read (𝟙 bits)).val) ∧
      ¬ ∃ d : SheafGraph bits bits, d.val = varying := by
  refine ⟨⟨SheafGraph.read (𝟙 bits), rfl⟩, ?_⟩
  rintro ⟨d, hd⟩
  have h := d.property restriction true
  rw [hd, varying, MapTable.apply_read, MapTable.apply_read,
    if_neg (show ¬ Nonempty Empty from fun e => e.elim Empty.elim),
    if_pos (show Nonempty Unit from ⟨()⟩)] at h
  exact Bool.false_ne_true h

/-- A finite membership table recording the section itself. -/
def selected : MembershipTable bits := Tables.read fun p => p.2 = true

/-- A competing table looks only at the test, ignoring the section. -/
def inhabited : MembershipTable bits := Tables.read fun p => Nonempty p.1.unop

/-- A pair of distinct point answers at the same test. -/
theorem accepts_pair :
    accepts (F := bits) selected (op Unit) true ∧
      ¬ accepts (F := bits) selected (op Unit) false :=
  ⟨rfl, Bool.false_ne_true⟩

/-- A genuine subobject is distinguished from a table failing transport. -/
theorem membership_pair :
    LocalMembership (F := bits) selected ∧ ¬ LocalMembership (F := bits) inhabited := by
  constructor
  · refine ⟨fun _ _ _ _ h => h, ?_⟩
    intro U x S hS h
    rw [GrothendieckTopology.bot_covering] at hS
    subst S
    exact h (𝟙 U.unop) trivial
  · intro h
    have e : Nonempty Empty := h.1 restriction true (show Nonempty Unit from ⟨()⟩)
    exact e.elim Empty.elim

/-- Both membership answers persist after checking the subsheaf equations. -/
theorem checked_pair :
    let d : Subtable bits := ⟨selected, membership_pair.1⟩
    Subtable.mem d (op Unit) true ∧ ¬ Subtable.mem d (op Unit) false :=
  accepts_pair

/-- Combining two carrier tables preserves transport certificates and cannot hide
an invalid identity graph at the first sort. -/
theorem mixed_transport_pair :
    let X := fun _ : Bool => sections.obj
    Nonempty (MixedTransport X) ∧
      ¬ ∃ d : MixedTransport X, ((mixedTransport X).symm d false).table = collapse := by
  intro X
  refine ⟨⟨mixedTransport X (fun _ => Transport.read sections)⟩, ?_⟩
  rintro ⟨d, h⟩
  exact transport_pair.2 ⟨(mixedTransport X).symm d false, h⟩

/-- In a mixed family of sheaf graphs the second sort still detects failure of
naturality along the arrow from the empty test. -/
theorem mixed_graph_pair :
    let F := fun _ : Bool => bits
    Nonempty (MixedGraphs F F) ∧
      ¬ ∃ d : MixedGraphs F F, ((mixedGraphs F F).symm d true).val = varying := by
  intro F
  refine ⟨⟨mixedGraphs F F (fun _ => SheafGraph.read (𝟙 bits))⟩, ?_⟩
  rintro ⟨d, h⟩
  exact naturality_pair.2 ⟨(mixedGraphs F F).symm d true, h⟩

/-- Mixed membership accepts the actual two-block subobject. A competing block
that tests only inhabitation cannot be part of any such table. -/
theorem mixed_membership_pair :
    let F := fun _ : Bool => bits
    Nonempty (MixedMembership F) ∧
      ¬ ∃ d : MixedMembership F, ((mixedMembership F).symm d true).val = inhabited := by
  intro F
  refine ⟨⟨mixedMembership F (fun _ => ⟨selected, membership_pair.1⟩)⟩, ?_⟩
  rintro ⟨d, h⟩
  have e := ((mixedMembership F).symm d true).property
  rw [h] at e
  exact membership_pair.2 e

/-- The trivial topology distinguishes covering truth from covering falsity. -/
theorem covered_pair :
    Covered ⊥ (op Unit) (fun _ _ => True) ∧
      ¬ Covered ⊥ (op Unit) (fun _ _ => False) := by
  refine ⟨⟨⊤, GrothendieckTopology.bot_covering.mpr rfl, fun _ _ _ => trivial⟩, ?_⟩
  rintro ⟨S, hs, h⟩
  rw [GrothendieckTopology.bot_covering] at hs
  subst S
  exact h (𝟙 _) trivial

/-- On the same category, allowing the empty sieve separates the singleton and empty carriers. -/
theorem matching_pair :
    Matching (GrothendieckTopology.discrete (Type 0))
      ((CategoryTheory.Functor.const _).obj Unit) ∧
      ¬ Matching (GrothendieckTopology.discrete (Type 0))
        ((CategoryTheory.Functor.const _).obj Empty) :=
  matching_empty_cover Unit

end

end SHIGURE.Reconstruction.SheafTables.Examples
