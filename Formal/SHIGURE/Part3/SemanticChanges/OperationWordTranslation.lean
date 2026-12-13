import Formal.SHIGURE.Part1.ProtocolGenerated
import Mathlib.Data.Part

/-!
# Typed partial words and translated executions

Theorem 7.2 separates forward simulation from reflection of domains. Words
are mathlib quiver paths; their partial values are mathlib `Part` values.
Example 7.3 uses the same translation, including empty target words.

## Implementation notes

The source and target may have different sort and operation types in one common universe.
Observation maps are indexed by source sorts, allowing their value types to
be shared along a noninjective sort translation without equality transports.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges

/-- The typed partial unary operations of Theorem 7.2; a total operation is
represented by an everywhere-defined `Part` value. -/
structure PartialSystem (V : Type u) [Quiver.{u} V] where
  /-- States at the declared sorts, with no nonemptiness requirement. -/
  State : V → Type u
  /-- One named partial operation per generating arrow. -/
  step {s t : V} (e : s ⟶ t) : State s → Part (State t)

namespace PartialSystem

variable {V : Type u} [Quiver.{u} V]

/-- Evaluate a finite word in execution order, retaining its exact domain. -/
def run (A : PartialSystem V) {s : V} : {t : V} → Quiver.Path s t → A.State s → Part (A.State t)
  | _, .nil, x => Part.some x
  | _, .cons p e, x => (A.run p x).bind (A.step e)

/-- Empty words have identity execution and full domain. -/
@[simp] theorem run_nil (A : PartialSystem V) {s : V} (x : A.State s) :
    A.run (.nil : Quiver.Path s s) x = Part.some x := rfl

/-- Appending a generator executes it after the prefix. -/
@[simp] theorem run_cons (A : PartialSystem V) {s t r : V}
    (p : Quiver.Path s t) (e : t ⟶ r) (x : A.State s) :
    A.run (.cons p e) x = (A.run p x).bind (A.step e) := rfl

/-- Concatenation of words is composition of their partial executions. -/
theorem run_comp (A : PartialSystem V) {s t r : V}
    (p : Quiver.Path s t) (q : Quiver.Path t r) (x : A.State s) :
    A.run (p.comp q) x = (A.run p x).bind (A.run q) := by
  induction q with
  | nil =>
      change A.run p x = (A.run p x).bind Part.some
      exact (Part.bind_some_right _).symm
  | cons q e ih =>
      change (A.run (p.comp q) x).bind (A.step e) =
        (A.run p x).bind (fun y => (A.run q y).bind (A.step e))
      rw [ih, Part.bind_assoc]

end PartialSystem

/-- The finite-word translation of Theorem 7.2, allowing empty words. -/
structure WordTranslation (V W : Type u) [Quiver.{u} V] [Quiver.{u} W] where
  /-- Translation of state sorts. -/
  onSort : V → W
  /-- Translation of each generator to a typed finite target word. -/
  onEdge {s t : V} (e : s ⟶ t) : Quiver.Path (onSort s) (onSort t)

namespace WordTranslation

variable {V W : Type u} [Quiver.{u} V] [Quiver.{u} W]

/-- The identity translation retains every sort and generator. -/
def identity (V : Type u) [Quiver.{u} V] : WordTranslation V V where
  onSort := id
  onEdge e := e.toPath

/-- Extend a generator translation to all finite words. -/
def word (τ : WordTranslation V W) {s : V} : {t : V} →
    Quiver.Path s t → Quiver.Path (τ.onSort s) (τ.onSort t)
  | _, .nil => .nil
  | _, .cons p e => (τ.word p).comp (τ.onEdge e)

/-- Theorem 7.2 induction rule. The path recursion starts with the identity word at the translated
sort, including translations that erase a generator. -/
@[simp] theorem word_nil (τ : WordTranslation V W) (s : V) :
    τ.word (.nil : Quiver.Path s s) = .nil := rfl

/-- Translating a concatenation concatenates the translations. -/
theorem word_comp (τ : WordTranslation V W) {s t r : V}
    (p : Quiver.Path s t) (q : Quiver.Path t r) :
    τ.word (p.comp q) = (τ.word p).comp (τ.word q) := by
  induction q with
  | nil => rfl
  | cons q e ih =>
      simp only [Quiver.Path.comp_cons, word, ih, Quiver.Path.comp_assoc]

/-- Compose translations by substituting the second finite word into each edge
of the first, as in Theorem 7.2. -/
def comp {Z : Type u} [Quiver.{u} Z] (τ : WordTranslation V W)
    (υ : WordTranslation W Z) : WordTranslation V Z where
  onSort s := υ.onSort (τ.onSort s)
  onEdge e := υ.word (τ.onEdge e)

/-- Iterated translation agrees with the composite translation on every word. -/
theorem comp_word {Z : Type u} [Quiver.{u} Z] (τ : WordTranslation V W)
    (υ : WordTranslation W Z) {s t : V} (w : Quiver.Path s t) :
    (τ.comp υ).word w = υ.word (τ.word w) := by
  induction w with
  | nil => rfl
  | cons w e ih =>
      change ((τ.comp υ).word w).comp (υ.word (τ.onEdge e)) =
        υ.word ((τ.word w).comp (τ.onEdge e))
      rw [ih, word_comp]

end WordTranslation

variable {V W : Type u} [Quiver.{u} V] [Quiver.{u} W]

/-- The state-map data in Equation (7.1), before imposing preservation. -/
structure StateMap (τ : WordTranslation V W) (A : PartialSystem V) (B : PartialSystem W) where
  /-- One arbitrary state function per source sort. -/
  mapState (s : V) : A.State s → B.State (τ.onSort s)

/-- State maps are determined by their actual sortwise functions. -/
@[ext] theorem StateMap.ext {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}
    {h k : StateMap τ A B} (same : ∀ s x, h.mapState s x = k.mapState s x) : h = k := by
  cases h
  cases k
  congr 1
  funext s x
  exact same s x

/-- Composition of state maps follows the actual sort and word translations. -/
def StateMap.comp {Z : Type u} [Quiver.{u} Z] {τ : WordTranslation V W}
    {υ : WordTranslation W Z} {A : PartialSystem V} {B : PartialSystem W}
    {C : PartialSystem Z} (h : StateMap τ A B) (k : StateMap υ B C) :
    StateMap (τ.comp υ) A C where
  mapState s x := k.mapState (τ.onSort s) (h.mapState s x)

/-- Equation (7.1), first two clauses: each generator has forward domain
preservation and commutes with its translated execution. -/
def ForwardSimulation {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}
    (h : StateMap τ A B) : Prop :=
  ∀ {s t : V} (e : s ⟶ t) (x : A.State s) (hx : (A.step e x).Dom),
    ∃ hy : (B.run (τ.onEdge e) (h.mapState s x)).Dom,
      h.mapState t ((A.step e x).get hx) = (B.run (τ.onEdge e) (h.mapState s x)).get hy

/-- The additional reflection hypothesis of Theorem 7.2, kept separate from
forward simulation. -/
def ReflectsDomains {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}
    (h : StateMap τ A B) : Prop :=
  ∀ {s t : V} (e : s ⟶ t) (x : A.State s),
    (A.step e x).Dom ↔ (B.run (τ.onEdge e) (h.mapState s x)).Dom

/-- Membership form of the induction in Theorem 7.2, used to retain values
without selecting domain witnesses during concatenation. -/
private theorem run_mem_forward {τ : WordTranslation V W}
    {A : PartialSystem V} {B : PartialSystem W}
    (h : StateMap τ A B) (preserves : ForwardSimulation h)
    {s t : V} (w : Quiver.Path s t) (x : A.State s) (y : A.State t)
    (hy : y ∈ A.run w x) : h.mapState t y ∈ B.run (τ.word w) (h.mapState s x) := by
  induction w with
  | nil =>
      have hxy : y = x := Part.mem_some_iff.mp hy
      subst y
      exact Part.mem_some _
  | cons w e ih =>
      obtain ⟨z, hz, hzy⟩ := Part.mem_bind_iff.mp hy
      have hdom := Part.dom_iff_mem.mpr ⟨y, hzy⟩
      obtain ⟨hB, hvalue⟩ := preserves e z hdom
      have hstep : h.mapState _ y ∈ B.run (τ.onEdge e) (h.mapState _ z) := by
        rw [Part.get_eq_of_mem hzy hdom] at hvalue
        rw [hvalue]
        exact Part.get_mem hB
      rw [WordTranslation.word, PartialSystem.run_comp]
      exact Part.mem_bind (ih z hz) hstep

/-- Theorem 7.2, first conclusion: every executable source word translates to
an executable target word. -/
theorem run_dom_forward {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}
    (h : StateMap τ A B) (preserves : ForwardSimulation h)
    {s t : V} (w : Quiver.Path s t) (x : A.State s) (hx : (A.run w x).Dom) :
    (B.run (τ.word w) (h.mapState s x)).Dom := by
  exact Part.dom_iff_mem.mpr
    ⟨h.mapState t ((A.run w x).get hx),
      run_mem_forward h preserves w x _ (Part.get_mem hx)⟩

/-- Theorem 7.2, second conclusion: the actual values commute for every word. -/
theorem run_value {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}
    (h : StateMap τ A B) (preserves : ForwardSimulation h)
    {s t : V} (w : Quiver.Path s t) (x : A.State s) (hx : (A.run w x).Dom) :
    h.mapState t ((A.run w x).get hx) =
      (B.run (τ.word w) (h.mapState s x)).get (run_dom_forward h preserves w x hx) := by
  exact (Part.eq_get_iff_mem _).mpr
    (run_mem_forward h preserves w x _ (Part.get_mem hx))

/-- Theorem 7.2, third conclusion: every endpoint observation is preserved. -/
theorem run_observation {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}
    (h : StateMap τ A B) (preserves : ForwardSimulation h) (O : V → Type u)
    (oA : ∀ s, A.State s → O s) (oB : ∀ s, B.State (τ.onSort s) → O s)
    (observes : ∀ s x, oB s (h.mapState s x) = oA s x)
    {s t : V} (w : Quiver.Path s t) (x : A.State s) (hx : (A.run w x).Dom) :
    oB t ((B.run (τ.word w) (h.mapState s x)).get (run_dom_forward h preserves w x hx)) =
      oA t ((A.run w x).get hx) := by
  rw [← run_value h preserves w x hx]
  exact observes t _

/-- Theorem 7.2: reflection on generators implies exact reflection on every word. -/
theorem run_dom_iff {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}
    (h : StateMap τ A B) (preserves : ForwardSimulation h) (reflects : ReflectsDomains h)
    {s t : V} (w : Quiver.Path s t) (x : A.State s) :
    (A.run w x).Dom ↔ (B.run (τ.word w) (h.mapState s x)).Dom := by
  refine ⟨run_dom_forward h preserves w x, ?_⟩
  induction w with
  | nil =>
      intro _
      exact Part.some_dom x
  | cons w e ih =>
      intro htarget
      rw [WordTranslation.word, PartialSystem.run_comp] at htarget
      obtain ⟨hprefix, hstep⟩ := Part.bind_dom.mp htarget
      have hsource := ih hprefix
      have hvalue := run_value h preserves w x hsource
      rw [← hvalue] at hstep
      exact Part.bind_dom.mpr ⟨hsource, (reflects e _).mpr hstep⟩

end SHIGURE.SemanticChanges
