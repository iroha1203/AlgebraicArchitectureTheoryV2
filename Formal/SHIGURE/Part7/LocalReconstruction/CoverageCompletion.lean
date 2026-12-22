import Formal.SHIGURE.Part6.PartialPresentations.WorldEquivalence
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageTables

/-! # Structural completion of the union (Proposition 19.14)

The graph axioms and the reference background are imposed separately.
They are necessary and sufficient for a completion with the specified
assignment. The argument recovers a unique world at this assignment
before testing any required Law.

## Implementation notes

Recover the world first from the primitive graph laws, preserving the given
assignment. Then test the entire reference background of Definition 18.1 on this
world. Building background membership into the graph laws would hide the separate
obligation in Proposition 19.14.
-/

noncomputable section

universe u w

namespace SHIGURE.Reconstruction.Coverage

open Observation

variable {σ : Signature.{u}} {F : Frame σ} {I : Type w}
  {D : Reports I (Item.Answer (F := F))}

/-- A world realizes the entire union of resolved answers. -/
def Realizes (D : Reports I (Item.Answer (F := F))) (a : World F) : Prop :=
  ∀ k x, Seen D k x → Entry.Matches a (k.record (.known x))

/-- Resolving a source in a world preserves its matching condition. -/
theorem resolved (a : World F) (k : Item F) (s : Source F k.Answer) :
    Entry.Matches a (k.record s) ↔ Entry.Matches a (k.record (.known (resolve a.slot s))) := by
  rw [resolve_slot]
  cases k <;> rfl

/-- Realizing the joined answers is equivalent to matching every constituent record. -/
theorem realizes_iff (P : I → Observation.Presentation F) (a : World F) :
    Realizes (reports P a.slot) a ↔ ∀ i r, r ∈ (P i).records → Entry.Matches a r := by
  constructor
  · intro h i r hr
    obtain ⟨k,s,rfl⟩ := Item.represents r
    exact (resolved a k s).mpr (h k _ ⟨i,s,hr,rfl⟩)
  · rintro h k x ⟨i,s,hs,rfl⟩
    exact (resolved a k s).mp (h i _ hs)

/-- All structural and reference constraints in the background are
retained. This statement involves no Law predicate. -/
theorem union_iff (P : I → Observation.Presentation F) (a : World F) :
    a ∈ (union P).Comp ↔ (∀ i, a ∈ (P i).background) ∧ Realizes (reports P a.slot) a := by
  rw [mem_union,realizes_iff]
  exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩

namespace Realizes

variable {a : World F} (m : Realizes D a) (h : Full D)

/-- A covered Boolean item in an actual realization determines the semantic truth value. -/
private theorem bit (h : Full D) (k : Item F) (hk : Required D k)
    (e : k.Answer ≃ ULift.{u} Bool) {p : Prop}
    (test : ∀ b, Seen D k b → (p ↔ (e b).down = true)) : p ↔ Seen D k (e.symm ⟨true⟩) := by
  rw [test _ (h.reported k hk),h.seen_iff k hk,← e.apply_eq_iff_eq,Equiv.apply_symm_apply]
  exact ⟨fun q => congrArg ULift.up q,fun q => congrArg ULift.down q⟩

include m h

/-- The native operation graph has exactly the membership bits recorded in the union. -/
theorem graph (o : Operation σ) (x y) :
    a.model.Graph o x y ↔ Graph D o x y :=
  bit h (.graph o x y) trivial (Equiv.refl _) (m _)

/-- An input belongs to a relation exactly when its positive bit was reported. -/
theorem relation (r : σ.Rel) (x) :
    x ∈ a.model.relation r ↔ Seen D (.relation r x) ⟨true⟩ :=
  bit h (.relation r x) trivial (Equiv.refl _) (m _)

/-- The semantic partial domain coincides with the joined domain reports. -/
theorem domain (p : σ.Partial) (x) :
    x ∈ a.model.partialDomain p ↔ x ∈ Domain D p :=
  bit h (.domain p x) trivial (Equiv.refl _) (m _)

/-- The actual structure laws of a realizing world imply the raw structural tests. -/
theorem structural : Structural D := by
  have graphs (o : Operation σ) : Graph D o = a.model.Graph o :=
    funext fun x => funext fun y => propext (m.graph h o x y).symm
  have dom (p : σ.Partial) : Domain D p = a.model.partialDomain p :=
    Set.ext fun x => (m.domain h p x).symm
  exact ⟨fun f => by rw [graphs]; exact a.graph_laws.1 f,
    fun p => by rw [graphs,dom]; exact a.graph_laws.2.2 p,
    fun q => by rw [graphs]; exact a.graph_laws.2.1 q,
    fun o x y hy => (m.graph h o x y).mp (m (.output o x) y hy)⟩

/-- All finite tables agree with the reading of any realizing structure. -/
theorem read : Primitive.read a.model = h.primitive := by
  have eq (o : Operation σ) (x y) : a.model.Graph o x y ↔ Primitive.graph h.primitive o x y := by
    rw [h.graph_eq (m.structural h)]
    exact m.graph h o x y
  apply Tables.ext
  intro k
  cases k with
  | total f x y => exact congrArg ULift.up (propext (eq (.total f) x y))
  | partialOp p x y => exact congrArg ULift.up (propext (eq (.partialOp p) x y))
  | relation r x => exact congrArg ULift.up (propext
      ((m.relation h r x).trans (h.relation_iff r x).symm))
  | domain p x =>
    change ULift.up (x ∈ a.model.partialDomain p) = ULift.up (x ∈ Primitive.domain h.primitive p)
    rw [h.domain_eq]
    exact congrArg ULift.up (propext (m.domain h p x))
  | quantity q x =>
    exact (a.model.graph_quantity_iff q x _).mp (m _ _ (h.quantity q x))
  | constant f hf x =>
    exact (a.model.graph_total_iff f x _).mp (m _ _ (h.constant f hf x))

end Realizes

namespace Full

variable (h : Full D) (g : Structural D) (z : Names F)

/-- Assemble from the independently checked graphs and append the named values. -/
def world : World F :=
  World.ofModel (Primitive.assemble h.primitive (h.valid g)) rfl z

/-- The reconstructed world's slot assignment is the originally specified one. -/
theorem slot : (h.world g z).slot = z := World.slot_ofModel _ _ _

/-- Forgetting the assignment gives the structure assembled from the reduced primitives. -/
theorem model : (h.world g z).model = Primitive.assemble h.primitive (h.valid g) :=
  World.model_ofModel _ _ _

/-- Reading the reconstructed structure recovers all reduced tables. -/
theorem read_world : Primitive.read (h.world g z).model = h.primitive := by
  let pack : Structure σ → Σ X, Primitive (σ := σ) X := fun a => ⟨a.carrier,Primitive.read a⟩
  have eq : Primitive.read (h.world g z).model =
      Primitive.read (Primitive.assemble h.primitive (h.valid g)) :=
    eq_of_heq (Sigma.mk.inj (congrArg pack (h.model g z))).2
  exact eq.trans (Primitive.read_assemble _ _)

/-- Assembly recovers even the reports forgotten by the reduction, and
also the explicitly false membership reports. -/
theorem realizes : Realizes D (h.world g z) := by
  have bit (k : Item F) (x : k.Answer) (hx : Seen D k x) (y : k.Answer) :
      Seen D k y ↔ x = y :=
    ⟨agree_iff.mp h.agree k x y hx,fun e => e ▸ hx⟩
  have gr (o : Operation σ) (x y) :
      (h.world g z).model.Graph o x y ↔ Graph D o x y := by
    rw [← Primitive.graph_read,h.read_world,h.graph_eq g]
  intro k b hb
  cases k with
  | output o x => exact (gr o x b).mpr (g.value _ _ _ hb)
  | graph o x y =>
    exact (gr o x y).trans ((bit _ _ hb _).trans
      ⟨fun e => congrArg ULift.down e,fun e => congrArg ULift.up e⟩)
  | domain p x =>
    change x ∈ Primitive.domain (Primitive.read (h.world g z).model) p ↔ b.down = true
    rw [h.read_world,h.domain_eq]
    exact (bit _ _ hb _).trans ⟨fun e => congrArg ULift.down e,fun e => congrArg ULift.up e⟩
  | relation r x =>
    change x ∈ Primitive.relation (Primitive.read (h.world g z).model) r ↔ b.down = true
    rw [h.read_world,h.relation_iff]
    exact (bit _ _ hb _).trans ⟨fun e => congrArg ULift.down e,fun e => congrArg ULift.up e⟩

/-- Every realizing world has this exact structure, even if it uses a
different slot assignment giving the same reported answers. -/
theorem unique_structure {a : World F} (m : Realizes D a) :
    a.model = Primitive.assemble h.primitive (h.valid g) := by
  refine (Primitive.assemble_read a.model).symm.trans ?_
  let asm : {b : Primitive (σ := σ) F.carrier // Primitive.Valid b} → Structure σ :=
    fun b => Primitive.assemble b.val b.property
  exact congrArg asm (Subtype.ext (m.read h) :
    (⟨_,Primitive.valid_read a.model⟩ : {b // Primitive.Valid (σ := σ) (X := F.carrier) b}) =
      ⟨_,h.valid g⟩)

/-- The structural conditions are exact, before adding any reference or Law. -/
theorem structural_iff (h : Full D) (z : Names F) :
    Structural D ↔ ∃! a : World F, a.slot = z ∧ Realizes D a := by
  refine ⟨fun g => ⟨h.world g z,⟨h.slot g z,h.realizes g z⟩,?_⟩,
    fun ⟨_,ha,_⟩ => ha.2.structural h⟩
  intro a ha
  exact World.ext ((h.unique_structure g ha.2).trans (h.model g z).symm)
    (ha.1.trans (h.slot g z).symm)

end Full

variable (P : I → Observation.Presentation F) (z : Names F) (h : Full (reports P z))

/-- The actual reference conditions of every presentation can now be
checked on a single world. No structure is supplied with the input. -/
theorem completion_iff :
    (∃ g : Structural (reports P z), ∀ i, h.world g z ∈ (P i).background) ↔
      ∃! a : World F, a.slot = z ∧ a ∈ (union P).Comp := by
  have realizes (a : World F) (e : a.slot = z) (p : a ∈ (union P).Comp) :
      Realizes (reports P z) a := e ▸ ((union_iff P a).mp p).2
  constructor
  · rintro ⟨g,hb⟩
    refine ⟨h.world g z,⟨h.slot g z,(union_iff _ _).mpr ⟨hb,?_⟩⟩,?_⟩
    · rw [h.slot]
      exact h.realizes g z
    · intro a ha
      exact World.ext ((h.unique_structure g (realizes a ha.1 ha.2)).trans (h.model g z).symm)
        (ha.1.trans (h.slot g z).symm)
  · rintro ⟨a,⟨e,p⟩,_⟩
    have m := realizes a e p
    have g := m.structural h
    have eq : h.world g z = a :=
      World.ext ((h.model g z).trans (h.unique_structure g m).symm) ((h.slot g z).trans e.symm)
    exact ⟨g,eq.symm ▸ ((union_iff P a).mp p).1⟩

end SHIGURE.Reconstruction.Coverage
