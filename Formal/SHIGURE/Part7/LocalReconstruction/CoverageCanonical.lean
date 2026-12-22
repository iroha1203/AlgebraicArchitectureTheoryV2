import Formal.SHIGURE.Part7.LocalReconstruction.CoverageLaws

/-! # Splitting a completed model into single-record sources

Every Chapter 18 world gives actual Chapter 19 sources with one typed
entry each. The union is complete, including the undefined-input
convention, and reading the union agrees exactly with the original
reading. Hence all local objects occur in the reconstruction.

## Implementation notes

Use one genuine matching pair as the source index in Proposition 19.14. Indexing by
every potential output instead would force a spurious answer outside the partial
domain. The matching-pair construction requires no enumeration of the carrier or the
set of items.
-/

noncomputable section

universe u w

namespace SHIGURE.Reconstruction.Coverage

open Observation

variable {σ : Signature.{u}} {F : Frame σ}

/-- Two values of the same item in one world agree by graph uniqueness or uniqueness of truth
bits. -/
theorem known_unique (a : World F) (k : Item F) (x y : k.Answer)
    (hx : Entry.Matches a (k.record (.known x))) (hy : Entry.Matches a (k.record (.known y))) :
    x = y := by
  cases k with
  | output o e => exact a.model.graph_rightUnique o hx hy
  | relation | domain | graph =>
    exact congrArg ULift.up (Bool.eq_iff_iff.mpr (Iff.trans (Iff.symm hx) hy))

/-- No extra overlap hypothesis is needed on a family with a common
realization. This implication makes no coverage assumption. -/
theorem Realizes.agree {I : Type w} {D : Reports I (Item.Answer (F := F))} {a : World F}
    (m : Realizes D a) : Agree D :=
  agree_iff.mpr fun k x y hx hy => known_unique a k x y (m k x hx) (m k y hy)

namespace Canonical

variable (a : World F)

/-- A present output or the actual truth value of a membership item. -/
abbrev Index := {p : (k : Item F) × k.Answer // Entry.Matches a (p.1.record (.known p.2))}

/-- Each source contributes exactly one partial record. -/
def data : Sources F (Index a) where
  background := Set.univ
  Name _ := PUnit.{1}
  identify i _ := i.val.1
  records i := [⟨PUnit.unit,.known i.val.2⟩]

/-- Split the Chapter 19 family into single-source presentations. -/
abbrev family := (data a).single

/-- Resolve the single-entry reports with the original slot assignment. -/
abbrev answers := reports (family a) a.slot

/-- The original world is a common completion of its singleton presentations. -/
theorem union_mem : a ∈ (union (family a)).Comp := by
  rw [mem_union]
  intro i
  rw [family,Sources.mem_single]
  refine ⟨trivial,?_⟩
  intro r hr
  change r ∈ [i.val.1.record (.known i.val.2)] at hr
  exact (List.mem_singleton.mp hr).symm ▸ i.property

/-- The canonical answers are realized by the world from which they were read. -/
theorem realizes : Realizes (answers a) a :=
  ((union_iff (family a) a).mp (union_mem a)).2

/-- The union records precisely the true answer relation, including the
negative bits and the absence of outputs outside a partial domain. -/
theorem seen_iff (k : Item F) (x : k.Answer) :
    Seen (answers a) k x ↔ Entry.Matches a (k.record (.known x)) := by
  refine ⟨realizes a _ _,fun h => ?_⟩
  let i : Index a := ⟨⟨k,x⟩,h⟩
  exact ⟨i,.known x,⟨i,rfl,List.mem_singleton.mpr rfl⟩,rfl⟩

/-- Any semantic proposition can be stored as a lifted truth value for these observations. -/
private theorem bit (p : Prop) : ∃ b : ULift.{u} Bool, p ↔ b.down = true := by
  classical
  exact ⟨⟨decide p⟩,decide_eq_true_iff.symm⟩

/-- The matching pairs cover every required item, including defined partial outputs. -/
theorem full : Full (answers a) := by
  refine ⟨?_,(realizes a).agree⟩
  intro k hk
  simp only [seen_iff]
  cases k with
  | relation r x => exact bit (x ∈ a.model.relation r)
  | graph o x y => exact bit (a.model.Graph o x y)
  | domain p x => exact bit (x ∈ a.model.partialDomain p)
  | output o x =>
    cases o with
    | total f => exact (a.graph_laws.1 f).2 x
    | quantity q => exact (a.graph_laws.2.1 q).2 x
    | partialOp p =>
      have hx : x ∈ a.model.partialDomain p :=
        ((seen_iff a (.domain p x) ⟨true⟩).mp hk).mpr rfl
      exact (a.graph_laws.2.2 p).2.2 x hx

/-- An actual common realization guarantees the structural graph tests. -/
theorem structural : Structural (answers a) := (realizes a).structural (full a)

/-- Splitting and joining restores every finite restriction. -/
theorem roundtrip : (full a).primitive = Primitive.read a.model :=
  ((realizes a).read (full a)).symm

/-- The canonical sequent test agrees with satisfaction by the original world. -/
theorem check (l : Law σ) : checks (answers a) l ↔ l.Holds a.model := by
  rw [(full a).checks_iff (structural a),roundtrip]
  exact Primitive.satisfies_read _ _

end Canonical

section Models

variable {T : Theory.{u}} {F : Frame T.signature}

open Canonical

/-- Every required model on the specified carriers can be split and
read back, without changing its named elements or its Law proofs. -/
theorem model_roundtrip (A : Model T) (e : A.obj.carrier = F.carrier) (z : Names F) :
    let a := World.ofModel A.obj e z
    ∃ laws : ∀ n, checks (answers a) (T.law n),
      tables (family a) a.slot (full a) (structural a) laws = LocalModel.read A := by
  let a := World.ofModel A.obj e z
  have he : a.model = A.obj := World.model_ofModel _ _ _
  have laws : ∀ n, checks (answers a) (T.law n) := by
    intro n
    rw [check,he]
    exact A.property n
  refine ⟨laws,?_⟩
  let B := tables (family a) a.slot (full a) (structural a) laws
  have hb : B.assemble = A := by
    apply CategoryTheory.ObjectProperty.FullSubcategory.ext
    exact ((full a).unique_structure (structural a) (realizes a)).symm.trans he
  exact B.read_assemble.symm.trans (congrArg LocalModel.read hb)

/-- In particular an independently specified local model has such a
presentation without adding any inhabitedness assumption on the sorts. -/
def bareFrame (L : LocalModel T) : Frame T.signature :=
  ⟨L.carrier,Set.univ,PEmpty,fun i => nomatch i⟩

/-- Every local model of Theorem 22.2 is read from a complete family with the required
sequents. -/
theorem local_roundtrip (L : LocalModel T) :
    ∃ (a : World (bareFrame L)) (laws : ∀ n, checks (answers a) (T.law n)),
      tables (family a) a.slot (full a) (structural a) laws = L := by
  obtain ⟨laws,h⟩ := model_roundtrip (F := bareFrame L) L.assemble rfl (fun i => nomatch i)
  exact ⟨_,laws,h.trans L.read_assemble⟩

end Models

end SHIGURE.Reconstruction.Coverage
