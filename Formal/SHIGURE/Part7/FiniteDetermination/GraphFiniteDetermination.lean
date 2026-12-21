import Formal.SHIGURE.Part1.ProtocolGenerated
import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-! # Finite determination by a protocol graph (Theorem 23.1)

## Implementation notes

A quiver keeps the names, directions, loops and parallel edges of the protocol.
Its visible automorphism acts on both vertices and names. A change starts with an
actual permutation of the total state space, so the permutations on the fibers
must be recovered. The visible vertex is the observation.

As in the renaming data of Part IV, the vertex and typed edge equivalences are
explicit inputs. This keeps the action on each retained name computable without
transporting the endpoints of an inverse arrow. Here only a single quiver is
involved, so we need no other renaming data. `VisibleAut.toQuivIso` uses
mathlib's `Quiv.isoOfEquiv` and its forward map is the prefunctor used on paths.

An embedding indexes independently specified rows of a table. This permits
the same proof for the full graph and a finite induced subgraph, even when
the visible automorphism carries retained vertices outside the chosen set.
Coherence is tested on the retained generators. Passing directly to a family
on global components would exclude locally coherent tables that do not extend.
-/

universe u v w z

namespace SHIGURE.FiniteDetermination

/-- Section 23.1. Separation concerns all global outputs at the fixed input. -/
abbrev Separates {Z : Type u} {T : Type v} (r : Z → T) := Function.Injective r

/-- Section 23.1. Every independently specified local table has a global extension. -/
abbrev Extends {Z : Type u} {T : Type v} (r : Z → T) := Function.Surjective r

/-- Section 23.1. For a chosen finite reading both conditions are required. -/
def Determining {Z : Type u} {T : Type v} (r : Z → T) : Prop := Separates r ∧ Extends r

/-- The reading criterion gives exactly one global solution for each local table. -/
theorem determining_iff_existsUnique {Z : Type u} {T : Type v} (r : Z → T) :
    Determining r ↔ ∀ t, ∃! x, r x = t := Function.bijective_iff_existsUnique r

open CategoryTheory

namespace Graph

/-- A visible graph automorphism of Theorem 23.1 permutes the typed edge names as well. -/
@[ext] structure VisibleAut (V : Type u) [Quiver.{v} V] where
  /-- The action on the visible observation. -/
  vertex : Equiv.Perm V
  /-- All operation names are retained, including parallel names. -/
  edge : ∀ {a b : V}, (a ⟶ b) ≃ (vertex a ⟶ vertex b)

variable {V : Type u} [Quiver.{v} V] {K : Type w} {W : Type z}

/-- The visible identity used for vertex-fixing automorphisms in Section 23.3. -/
def VisibleAut.refl (V : Type u) [Quiver.{v} V] : VisibleAut V :=
  ⟨Equiv.refl V, fun {_ _} => Equiv.refl _⟩

/-- The operation renaming as a quiver map. -/
def VisibleAut.toPrefunctor (σ : VisibleAut V) : V ⥤q V where
  obj := σ.vertex
  map := σ.edge

/-- The supplied permutations give an automorphism in mathlib's category of quivers. -/
def VisibleAut.toQuivIso (σ : VisibleAut V) : Quiv.of V ≅ Quiv.of V :=
  Quiv.isoOfEquiv σ.vertex (fun _ _ => σ.edge)

/-- The isomorphism acts on vertices and named edges by the given renaming. -/
theorem VisibleAut.toQuivIso_hom (σ : VisibleAut V) :
    σ.toQuivIso.hom = σ.toPrefunctor.toQuivHom := rfl

/-- Theorem 23.1 specifies identity transport in the internal coordinate for every name. -/
def step {a b : V} (_e : a ⟶ b) (x : K) : K := x

/-- A reversible protocol change covers the given visible map and commutes
with the specified transport along each named edge. -/
@[ext] structure Change (σ : VisibleAut V) (K : Type w) where
  /-- A permutation on all pairs of a vertex and an internal state. -/
  state : Equiv.Perm (V × K)
  /-- The observed vertex follows the prescribed visible change. -/
  covers : ∀ a x, (state (a, x)).1 = σ.vertex a
  /-- Generator square for the source edge and its prescribed new name. -/
  square : ∀ {a b : V} (e : a ⟶ b) (x : K),
    (state (b, step e x)).2 = step (σ.edge e) (state (a, x)).2

/-- Equality of rows along every retained edge, checked without any global extension. -/
def Coherent (i : W ↪ V) (p : W → Equiv.Perm K) : Prop :=
  ∀ {a b : W}, (i a ⟶ i b) → p a = p b

/-- The independent local test is exactly preservation of every retained
operation under its visible renaming. No invariance of the retained set is needed. -/
theorem coherent_iff_squares (σ : VisibleAut V) (i : W ↪ V) (p : W → Equiv.Perm K) :
    Coherent i p ↔ ∀ {a b : W} (e : i a ⟶ i b) (x : K),
      p b (step e x) = step (σ.edge e) (p a x) :=
  ⟨fun hp _ _ e x => (Equiv.congr_fun (hp e) x).symm,
    fun h _ _ e => Equiv.ext fun x => (h e x).symm⟩

/-- The local outputs of Theorem 23.1 consist of whole permutations at retained vertices. -/
abbrev Table (i : W ↪ V) (K : Type w) :=
  {p : W → Equiv.Perm K // Coherent i p}

/-- Retaining all edges between the vertices of a finite set uses the subtype inclusion. -/
abbrev inclusion (F : Finset V) : F ↪ V := Function.Embedding.subtype (· ∈ F)

namespace Change

variable {σ : VisibleAut V}

/-- The inverse of a covering permutation maps the fiber at σ(a) back to a. -/
theorem symm_covers (h : Change σ K) (a : V) (x : K) :
    (h.state.symm (σ.vertex a, x)).1 = a := by
  apply σ.vertex.injective
  rw [← h.covers _ (h.state.symm (σ.vertex a, x)).2, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Recover both directions of the permutation on one internal fiber. -/
def perm (h : Change σ K) (a : V) : Equiv.Perm K where
  toFun x := (h.state (a, x)).2
  invFun x := (h.state.symm (σ.vertex a, x)).2
  left_inv x := by
    have pair : (σ.vertex a, (h.state (a, x)).2) = h.state (a, x) :=
      Prod.ext (h.covers a x).symm rfl
    exact congrArg Prod.snd ((congrArg h.state.symm pair).trans (h.state.symm_apply_apply _))
  right_inv x := by
    have pair : (a, (h.state.symm (σ.vertex a, x)).2) = h.state.symm (σ.vertex a, x) :=
      Prod.ext (h.symm_covers a x).symm rfl
    exact congrArg Prod.snd ((congrArg h.state pair).trans (h.state.apply_symm_apply _))

/-- Factorization in Theorem 23.1 recovers the original total state map pointwise. -/
theorem factorization (h : Change σ K) (a : V) (x : K) :
    h.state (a, x) = (σ.vertex a, h.perm a x) :=
  Prod.ext (h.covers a x) rfl

/-- Generator squares force equality of the two fiber permutations. -/
theorem perm_edge (h : Change σ K) {a b : V} (e : a ⟶ b) :
    h.perm a = h.perm b := Equiv.ext fun x => (h.square e x).symm

/-- Fiberwise extensionality uses both the fixed observation and the internal permutation. -/
theorem ext_perm {h g : Change σ K} (same : ∀ a, h.perm a = g.perm a) : h = g := by
  apply Change.ext
  apply Equiv.ext
  rintro ⟨a, x⟩
  rw [h.factorization, g.factorization, same]

/-- Assemble a protocol permutation from the independently tested vertex rows. -/
def ofPerm (σ : VisibleAut V) (p : V → Equiv.Perm K)
    (hp : Coherent (Function.Embedding.refl V) p) : Change σ K where
  state := (Equiv.prodCongrRight p).trans (σ.vertex.prodCongr (Equiv.refl K))
  covers _ _ := rfl
  square e x := (Equiv.congr_fun (hp e) x).symm

/-- The actual permutation assembled from vertex rows keeps both coordinates. -/
theorem state_ofPerm (σ : VisibleAut V) (p : V → Equiv.Perm K)
    (hp : Coherent (Function.Embedding.refl V) p) (a : V) (x : K) :
    (ofPerm σ p hp).state (a, x) = (σ.vertex a, p a x) := rfl

/-- Reading the assembled state change recovers the rows as permutations. -/
theorem perm_ofPerm (σ : VisibleAut V) (p : V → Equiv.Perm K)
    (hp : Coherent (Function.Embedding.refl V) p) (a : V) :
    (ofPerm σ p hp).perm a = p a := Equiv.ext fun _ => rfl

/-- Apply a single internal permutation at all vertices, preserving every operation. -/
def const (σ : VisibleAut V) (p : Equiv.Perm K) : Change σ K :=
  ofPerm σ (fun _ => p) (fun _ => rfl)

/-- The constant changes realize all possible values at any one retained vertex. -/
theorem perm_const (σ : VisibleAut V) (p : Equiv.Perm K) (a : V) :
    (const σ p).perm a = p := Equiv.ext fun _ => rfl

end Change

/-- Theorem 23.1, the map r on a chosen finite vertex set, retaining all induced edges. -/
def read (σ : VisibleAut V) (K : Type w) (F : Finset V) :
    Change σ K → Table (inclusion F) K :=
  fun h => ⟨fun a => h.perm a.val, fun e => h.perm_edge e⟩

/-- A projected row of the reading is the actual fiber permutation of the change. -/
theorem read_apply (σ : VisibleAut V) (K : Type w) (F : Finset V)
    (h : Change σ K) (a : F) : (read σ K F h).val a = h.perm a.val := rfl

namespace ThreePath

/-- The directed path 0 → 1 → 2 in the example following Theorem 23.1. -/
def path : Quiver (Fin 3) := ⟨fun a b => PLift (a.val + 1 = b.val)⟩

attribute [local instance] path

/-- The two observed endpoints, with no edge between them in the induced graph. -/
def ends : Finset (Fin 3) := {0, 2}

/-- The two visible endpoint rows may be specified independently. -/
theorem coherent_ends (p : ends → Equiv.Perm K) : Coherent (inclusion ends) p := by
  have noEdge : ∀ a b : Fin 3, a ∈ ends → b ∈ ends → a.val + 1 ≠ b.val := by decide
  intro a b e
  exact (noEdge a b a.property b.property e.down).elim

/-- The same split fails the independent coherence test when the first edge is retained. -/
theorem not_coherent_split :
    ¬ Coherent (Function.Embedding.refl (Fin 3)) (fun a =>
      if a = (0 : Fin 3) then Equiv.refl Bool else Equiv.swap false true) := by
  intro hp
  have eq := hp (a := 0) (b := 1) ⟨rfl⟩
  exact Bool.false_ne_true (Equiv.congr_fun eq false)

/-- All rows are forced by the middle row on the actual protocol. -/
theorem perm_eq_middle (σ : VisibleAut (Fin 3)) (h : Change σ K) (a : Fin 3) :
    h.perm a = h.perm 1 := by
  have cases3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  rcases cases3 a with rfl | rfl | rfl
  · exact h.perm_edge ⟨rfl⟩
  · rfl
  · exact (h.perm_edge (a := 1) (b := 2) ⟨rfl⟩).symm

/-- A single middle row both separates the actual changes and extends to a constant one. -/
theorem determining_middle (σ : VisibleAut (Fin 3)) (K : Type w) :
    Determining (read σ K {1}) := by
  let middle : ({1} : Finset (Fin 3)) := ⟨1, Finset.mem_singleton_self _⟩
  constructor
  · intro h g he
    apply Change.ext_perm
    intro a
    rw [perm_eq_middle σ h a, perm_eq_middle σ g a]
    exact congrFun (congrArg Subtype.val he) middle
  · intro t
    refine ⟨Change.const σ (t.val middle), Subtype.ext ?_⟩
    funext a
    rw [read_apply, Change.perm_const]
    exact congrArg t.val (Subtype.ext (Finset.mem_singleton.mp a.property).symm)

/-- The two endpoint rows still separate despite the loss of the middle vertex. -/
theorem separates_ends (σ : VisibleAut (Fin 3)) (K : Type w) :
    Separates (read σ K ends) := by
  intro h g he
  have h₀ : h.perm 0 = g.perm 0 :=
    congrFun (congrArg Subtype.val he) (⟨0, by decide⟩ : ends)
  apply Change.ext_perm
  intro a
  rw [perm_eq_middle σ h a, perm_eq_middle σ g a, ← perm_eq_middle σ h 0,
    ← perm_eq_middle σ g 0, h₀]

/-- The endpoint table assigning identity and a transposition has no extension. -/
theorem not_extends_ends (σ : VisibleAut (Fin 3)) (K : Type w) [Nontrivial K] :
    ¬ Extends (read σ K ends) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  let p : ends → Equiv.Perm K := fun a =>
    if a.val = 0 then Equiv.refl K else Equiv.swap x y
  intro he
  obtain ⟨h, hh⟩ := he ⟨p, coherent_ends p⟩
  have eq₀ : h.perm 0 = p ⟨0, by decide⟩ :=
    congrFun (congrArg Subtype.val hh) (⟨0, by decide⟩ : ends)
  have eq₂ : h.perm 2 = p ⟨2, by decide⟩ :=
    congrFun (congrArg Subtype.val hh) (⟨2, by decide⟩ : ends)
  have eq := eq₀.symm.trans ((perm_eq_middle σ h 0).trans
    ((perm_eq_middle σ h 2).symm.trans eq₂))
  exact hxy (by simpa [p] using Equiv.congr_fun eq x)

/-- The separating endpoints therefore do not determine the changes. -/
theorem not_determining_ends (σ : VisibleAut (Fin 3)) (K : Type w) [Nontrivial K] :
    ¬ Determining (read σ K ends) := fun h => not_extends_ends σ K h.2

/-- With no observed vertex even the two constant changes are indistinguishable. -/
theorem not_separates_empty (σ : VisibleAut (Fin 3)) (K : Type w) [Nontrivial K] :
    ¬ Separates (read σ K ∅) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (Equiv.Perm K)
  intro hs
  have eq : Change.const σ p = Change.const σ q :=
    hs (Subtype.ext (funext fun a => (Finset.notMem_empty _ a.property).elim))
  exact hpq (by simpa only [Change.perm_const] using congrArg (fun h => h.perm 0) eq)

/-- The empty table has a constant extension, giving the reverse contrast. -/
theorem extends_empty (σ : VisibleAut (Fin 3)) (K : Type w) :
    Extends (read σ K ∅) := by
  intro t
  exact ⟨Change.const σ (Equiv.refl K),
    Subtype.ext (funext fun a => (Finset.notMem_empty _ a.property).elim)⟩

end ThreePath

section Action

/-! ## Comparison with Part 1

Part 1 uses one universe for the state sorts, vertices and arrows. In that
presentation a sort already records the vertex of a state. For a change
over σ, the target readout is transported by the inverse vertex permutation
to express preservation in the fixed observation vocabulary.
-/

variable {A : Type u} [Quiver.{u} A] {B : Type u} {σ : VisibleAut A}

/-- The visible observation after a step is the target vertex of that step. -/
def observations (A : Type u) [Quiver.{u} A] : A ⥤q Type u where
  obj _ := A
  map {_ b} _ _ := b

/-- Identity internal transport, with the named operations reindexed along σ. -/
def action (σ : VisibleAut A) (B : Type u) : Protocol.Action (observations A) where
  state _ := B
  step e := Graph.step (σ.toPrefunctor.map e)
  observe a _ := σ.vertex.symm (σ.vertex a)

/-- The state at vertex a displays a in the source observation vocabulary. -/
theorem observe_action (σ : VisibleAut A) (B : Type u) (a : A) (x : B) :
    (action σ B).observe a x = a := σ.vertex.symm_apply_apply a

/-- Part 1's readout square holds for each named operation. -/
theorem action_observe_step (σ : VisibleAut A) (B : Type u)
    {a b : A} (e : a ⟶ b) (x : B) :
    (action σ B).observe b ((action σ B).step e x) =
      (observations A).map e ((action σ B).observe a x) :=
  observe_action σ B b _

/-- The two inverse state maps of a change supply the two Part 1 arrows. -/
def Change.actionIso (h : Change σ B) :
    action (VisibleAut.refl A) B ≅ action σ B where
  hom :=
    { state := fun a => h.perm a
      step_comm := fun e x => h.square e x
      observe_comm := fun a _ => σ.vertex.symm_apply_apply a }
  inv :=
    { state := fun a => (h.perm a).symm
      step_comm := fun e x => Equiv.congr_fun (congrArg Equiv.symm (h.perm_edge e).symm) x
      observe_comm := fun a _ => (σ.vertex.symm_apply_apply a).symm }
  hom_inv_id := Protocol.Action.hom_ext fun a x => (h.perm a).symm_apply_apply x
  inv_hom_id := Protocol.Action.hom_ext fun a x => (h.perm a).apply_symm_apply x

/-- Recover a fiber permutation from an isomorphism of actual protocol actions. -/
def actionPerm (e : action (VisibleAut.refl A) B ≅ action σ B) (a : A) : Equiv.Perm B where
  toFun := e.hom.state a
  invFun := e.inv.state a
  left_inv x := congrArg (fun f : action (VisibleAut.refl A) B ⟶ _ => f.state a x) e.hom_inv_id
  right_inv x := congrArg (fun f : action σ B ⟶ _ => f.state a x) e.inv_hom_id

/-- Theorem 23.1 classifies exactly the isomorphisms in the Part 1 generator presentation. -/
def changeEquivActionIso (σ : VisibleAut A) (B : Type u) :
    Change σ B ≃ (action (VisibleAut.refl A) B ≅ action σ B) where
  toFun := Change.actionIso
  invFun e := Change.ofPerm σ (actionPerm e)
    (fun f => Equiv.ext fun x => (e.hom.step_comm f x).symm)
  left_inv _ := Change.ext_perm fun _ => Equiv.ext fun _ => rfl
  right_inv _ := Iso.ext (Protocol.Action.hom_ext fun _ _ => rfl)

/-- In the Part 1 comparison the internal component is read at its original vertex. -/
theorem actionIso_read (h : Change σ B) (F : Finset A) (a : F) (x : B) :
    (changeEquivActionIso σ B h).hom.state a.val x = (read σ B F h).val a x := rfl

/-- The generator squares hold for every execution word. The target uses
the full path whose operation names were renamed by the visible automorphism. -/
theorem Change.path_naturality (h : Change σ B) {a b : A} (p : Quiver.Path a b) (x : B) :
    h.perm b (Protocol.Generated.pathValue (action (VisibleAut.refl A) B) p x) =
      Protocol.Generated.pathValue (action (VisibleAut.refl A) B)
        (σ.toPrefunctor.mapPath p) (h.perm a x) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, Protocol.Generated.pathValue_cons,
      Protocol.Generated.pathValue_cons, ← h.perm_edge e]
    exact ih

end Action

/-! ## Component families and restriction -/

/-- Only for computing undirected connectivity do we forget edge names and loops. -/
def undirected (V : Type u) [Quiver.{v} V] : SimpleGraph V :=
  SimpleGraph.fromRel fun a b : V => Nonempty (a ⟶ b)

/-- Every named generator gives equality of components, including a loop. -/
theorem component_eq_of_edge (i : W ↪ V) {a b : W} (e : i a ⟶ i b) :
    ((undirected V).comap i).connectedComponentMk a =
      ((undirected V).comap i).connectedComponentMk b := by
  by_cases h : i a = i b
  · rw [i.injective h]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨h, Or.inl ⟨e⟩⟩

/-- Equality on the retained directed generators propagates along an undirected walk. -/
theorem Coherent.eq_walk {i : W ↪ V} {p : W → Equiv.Perm K} (hp : Coherent i p)
    {a b : W} (walk : ((undirected V).comap i).Walk a b) : p a = p b := by
  induction walk with
  | nil => rfl
  | cons adj _ ih =>
    refine Eq.trans ?_ ih
    rcases adj.2 with h | h
    · exact h.elim fun e => hp e
    · exact h.elim fun e => (hp e).symm

/-- Theorem 23.1, local classification. Quotienting by walks preserves
exactly the permutations satisfying the retained generator equations. -/
def tableEquiv (i : W ↪ V) (K : Type w) :
    Table i K ≃ (((undirected V).comap i).ConnectedComponent → Equiv.Perm K) where
  toFun t := SimpleGraph.ConnectedComponent.lift t.val (fun _ _ p _ => Coherent.eq_walk t.property p)
  invFun p := ⟨p ∘ ((undirected V).comap i).connectedComponentMk,
    fun e => congrArg p (component_eq_of_edge i e)⟩
  left_inv _ := rfl
  right_inv _ := funext <| SimpleGraph.ConnectedComponent.ind fun _ => rfl

/-- The representative computation of the local classification. -/
theorem tableEquiv_mk (i : W ↪ V) (t : Table i K) (a : W) :
    tableEquiv i K t (((undirected V).comap i).connectedComponentMk a) = t.val a := rfl

/-- Record every vertex permutation and recover the original state bijection. -/
def changeEquivTable (σ : VisibleAut V) (K : Type w) :
    Change σ K ≃ Table (Function.Embedding.refl V) K where
  toFun h := ⟨h.perm, fun e => h.perm_edge e⟩
  invFun t := Change.ofPerm σ t.val t.property
  left_inv _ := Change.ext_perm fun _ => Change.perm_ofPerm _ _ _ _
  right_inv t := Subtype.ext (funext (Change.perm_ofPerm σ t.val t.property))

/-- Theorem 23.1, global classification for arbitrary K and any fixed visible change. -/
def changeEquiv (σ : VisibleAut V) (K : Type w) :
    Change σ K ≃ ((undirected V).ConnectedComponent → Equiv.Perm K) :=
  (changeEquivTable σ K).trans (tableEquiv (Function.Embedding.refl V) K)

/-- The permutation on a global component agrees with every representative row. -/
theorem changeEquiv_mk (σ : VisibleAut V) (h : Change σ K) (a : V) :
    changeEquiv σ K h ((undirected V).connectedComponentMk a) = h.perm a := rfl

/-- The component map j in (23.1) is induced by the actual subgraph inclusion. -/
def componentMap (F : Finset V) :
    ((undirected V).induce (F : Set V)).ConnectedComponent → (undirected V).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.comap (inclusion F) (undirected V))

/-- The component map takes a retained vertex to its original component. -/
theorem componentMap_mk (F : Finset V) (a : F) :
    componentMap F (((undirected V).induce (F : Set V)).connectedComponentMk a) =
    (undirected V).connectedComponentMk a.val := rfl

/-- Theorem 23.1. The actual reading conjugated by the two classifications
is precomposition by j, including at local components that j identifies. -/
theorem read_precompose (σ : VisibleAut V) (K : Type w) (F : Finset V) :
    tableEquiv (inclusion F) K ∘ read σ K F =
      (fun p => p ∘ componentMap F) ∘ changeEquiv σ K := by
  funext h
  exact funext <| SimpleGraph.ConnectedComponent.ind fun _ => rfl

/-- The precomposition description preserves separation in both directions. -/
theorem separates_iff_injective_precompose (σ : VisibleAut V) (K : Type w) (F : Finset V) :
    Separates (read σ K F) ↔
      Function.Injective (fun p : _ → Equiv.Perm K => p ∘ componentMap F) := by
  rw [Separates, ← (tableEquiv (inclusion F) K).injective.of_comp_iff (read σ K F),
    read_precompose, Function.Injective.of_comp_iff' _ (changeEquiv σ K).bijective]

/-- The precomposition description preserves extension of all tables in both directions. -/
theorem extends_iff_surjective_precompose (σ : VisibleAut V) (K : Type w) (F : Finset V) :
    Extends (read σ K F) ↔
      Function.Surjective (fun p : _ → Equiv.Perm K => p ∘ componentMap F) := by
  rw [Extends, ← Function.Surjective.of_comp_iff' (tableEquiv (inclusion F) K).bijective (read σ K F),
    read_precompose, Function.Surjective.of_comp_iff _ (changeEquiv σ K).surjective]

/-! ## Both chains of equivalences in (23.1) -/

/-- The second step of the separation criterion: every global component is hit
exactly when it contains a retained vertex. -/
theorem componentMap_surjective_iff (F : Finset V) :
    Function.Surjective (componentMap F) ↔
      ∀ c : (undirected V).ConnectedComponent, ∃ a ∈ F, a ∈ c.supp := by
  constructor
  · intro onto c
    obtain ⟨d, hd⟩ := onto c
    obtain ⟨a, rfl⟩ := d.exists_rep
    exact ⟨a.val, a.property, hd⟩
  · intro meets c
    obtain ⟨a, ha, hc⟩ := meets c
    exact ⟨((undirected V).induce (F : Set V)).connectedComponentMk ⟨a, ha⟩, hc⟩

/-- The second step of the extension criterion: the induced graph must
connect every pair of retained vertices connected in the full graph. -/
theorem componentMap_injective_iff (F : Finset V) :
    Function.Injective (componentMap F) ↔
      ∀ a b : F, (undirected V).Reachable a.val b.val →
        ((undirected V).induce (F : Set V)).Reachable a b := by
  constructor
  · intro inj a b ab
    exact SimpleGraph.ConnectedComponent.exact (inj
      (a₁ := ((undirected V).induce (F : Set V)).connectedComponentMk a)
      (a₂ := ((undirected V).induce (F : Set V)).connectedComponentMk b)
      (SimpleGraph.ConnectedComponent.sound ab))
  · intro connected c d eq
    obtain ⟨a, rfl⟩ := c.exists_rep
    obtain ⟨b, rfl⟩ := d.exists_rep
    exact SimpleGraph.ConnectedComponent.sound
      (connected a b (SimpleGraph.ConnectedComponent.exact eq))

/-- Theorem 23.1. The sufficient direction of separation also works on a trivial fiber. -/
theorem separates_of_surjective (σ : VisibleAut V) (K : Type w) {F : Finset V}
    (h : Function.Surjective (componentMap F)) : Separates (read σ K F) :=
  (separates_iff_injective_precompose σ K F).mpr h.injective_comp_right

/-- Theorem 23.1. Injectivity of j gives the extension using the identity
permutation on every unobserved component, with no hypothesis on K. -/
theorem extends_of_injective (σ : VisibleAut V) (K : Type w) {F : Finset V}
    (h : Function.Injective (componentMap F)) : Extends (read σ K F) :=
  (extends_iff_surjective_precompose σ K F).mpr
    (h.surjective_comp_right' fun _ => Equiv.refl K)

/-- Theorem 23.1, first line of (23.1). Two internal states supply distinct
permutations on any global component missed by j. -/
theorem separates_iff_surjective (σ : VisibleAut V) (K : Type w) [Nontrivial K] (F : Finset V) :
    Separates (read σ K F) ↔ Function.Surjective (componentMap F) :=
  (separates_iff_injective_precompose σ K F).trans Function.injective_comp_right_iff_surjective

/-- Theorem 23.1, second line of (23.1). Distinct permutations can be put on
any two different local components taken by j to the same component. -/
theorem extends_iff_injective (σ : VisibleAut V) (K : Type w) [Nontrivial K] (F : Finset V) :
    Extends (read σ K F) ↔ Function.Injective (componentMap F) :=
  (extends_iff_surjective_precompose σ K F).trans Function.surjective_comp_right_iff_injective

/-- Theorem 23.1, separation in terms of intersection with global components. -/
theorem separates_iff_meets (σ : VisibleAut V) (K : Type w) [Nontrivial K] (F : Finset V) :
    Separates (read σ K F) ↔
      ∀ c : (undirected V).ConnectedComponent, ∃ a ∈ F, a ∈ c.supp :=
  (separates_iff_surjective σ K F).trans (componentMap_surjective_iff F)

/-- Theorem 23.1, extension in terms of connectivity within the retained graph. -/
theorem extends_iff_reachable (σ : VisibleAut V) (K : Type w) [Nontrivial K] (F : Finset V) :
    Extends (read σ K F) ↔
      ∀ a b : F, (undirected V).Reachable a.val b.val →
        ((undirected V).induce (F : Set V)).Reachable a b :=
  (extends_iff_injective σ K F).trans (componentMap_injective_iff F)

/-- The two independent requirements together amount to a bijection of components. -/
theorem determining_iff_bijective (σ : VisibleAut V) (K : Type w) [Nontrivial K] (F : Finset V) :
    Determining (read σ K F) ↔ Function.Bijective (componentMap F) :=
  (and_congr (separates_iff_surjective σ K F) (extends_iff_injective σ K F)).trans and_comm

namespace ThreePath

attribute [local instance] path

/-- Theorem 23.1 on the three-vertex path: j hits every component but identifies
the two local components. The two tests use the actual Boolean protocol. -/
theorem componentMap_ends :
    Function.Surjective (componentMap ends) ∧ ¬ Function.Injective (componentMap ends) := by
  let σ := VisibleAut.refl (Fin 3)
  exact ⟨(separates_iff_surjective σ Bool ends).mp (separates_ends σ Bool),
    fun inj => not_extends_ends σ Bool (extends_of_injective σ Bool inj)⟩

end ThreePath

/-! ## The existence criterion and the degenerate cases -/

/-- Theorem 23.1. One choice per component suffices, even for infinitely many vertices. -/
noncomputable def representatives (V : Type u) [Quiver.{v} V]
    [Finite (undirected V).ConnectedComponent] : Finset V :=
  (Set.finite_range (fun c : (undirected V).ConnectedComponent => c.exists_rep.choose)).toFinset

/-- The chosen set contains exactly one vertex in each global component. -/
theorem unique_representative [Finite (undirected V).ConnectedComponent]
    (c : (undirected V).ConnectedComponent) :
    ∃! a, a ∈ representatives V ∧ a ∈ c.supp := by
  refine ⟨c.exists_rep.choose, ⟨?_, c.exists_rep.choose_spec⟩, ?_⟩
  · rw [representatives, Set.Finite.mem_toFinset]
    exact ⟨c, rfl⟩
  · rintro a ⟨ha, hc⟩
    rw [representatives, Set.Finite.mem_toFinset] at ha
    obtain ⟨d, rfl⟩ := ha
    have hdc : d = c := d.exists_rep.choose_spec.symm.trans hc
    rw [hdc]

/-- One representative per component simultaneously meets both graph criteria. -/
theorem componentMap_representatives_bijective (V : Type u) [Quiver.{v} V]
    [Finite (undirected V).ConnectedComponent] :
    Function.Bijective (componentMap (representatives V)) := by
  constructor
  · apply (componentMap_injective_iff _).mpr
    intro a b hab
    have hab' : a = b := Subtype.ext <|
      (unique_representative ((undirected V).connectedComponentMk a.val)).unique
        ⟨a.property, rfl⟩ ⟨b.property, SimpleGraph.ConnectedComponent.sound hab.symm⟩
    rw [hab']
  · apply (componentMap_surjective_iff _).mpr
    intro c
    obtain ⟨a, ha, hc⟩ := (unique_representative c).exists
    exact ⟨a, ha, hc⟩

/-- Theorem 23.1, the constructed finite reading works for any internal set. -/
theorem determining_representatives (σ : VisibleAut V) (K : Type w)
    [Finite (undirected V).ConnectedComponent] : Determining (read σ K (representatives V)) :=
  ⟨separates_of_surjective σ K (componentMap_representatives_bijective V).2,
    extends_of_injective σ K (componentMap_representatives_bijective V).1⟩

/-- Theorem 23.1, even separation alone forces finiteness and both cardinal bounds. -/
theorem finite_and_card_le_of_separates {σ : VisibleAut V} [Nontrivial K] {F : Finset V}
    (h : Separates (read σ K F)) :
    Finite (undirected V).ConnectedComponent ∧
      Nat.card (undirected V).ConnectedComponent ≤
        Nat.card ((undirected V).induce (F : Set V)).ConnectedComponent ∧
      Nat.card ((undirected V).induce (F : Set V)).ConnectedComponent ≤ F.card := by
  have hj := (separates_iff_surjective σ K F).mp h
  refine ⟨Finite.of_surjective _ hj, Nat.card_le_card_of_surjective _ hj, ?_⟩
  rw [← Nat.card_eq_finsetCard F]
  exact Nat.card_le_card_of_surjective
    ((undirected V).induce (F : Set V)).connectedComponentMk fun c => c.exists_rep

/-- Theorem 23.1. Existence of a single finite determining set is equivalent
to finiteness of the set of global undirected components. -/
theorem exists_determining_iff (σ : VisibleAut V) (K : Type w) [Nontrivial K] :
    (∃ F : Finset V, Determining (read σ K F)) ↔ Finite (undirected V).ConnectedComponent := by
  constructor
  · rintro ⟨F, h⟩
    exact (finite_and_card_le_of_separates h.1).1
  · intro h
    exact ⟨representatives V, determining_representatives σ K⟩

/-- Theorem 23.1, empty or singleton internal state: even the empty reading suffices. -/
theorem determining_of_subsingleton (σ : VisibleAut V) (K : Type w) [Subsingleton K]
    (F : Finset V) : Determining (read σ K F) := by
  constructor
  · intro _ _ _
    exact Change.ext_perm fun _ => Subsingleton.elim _ _
  · intro _
    exact ⟨Change.const σ (Equiv.refl K), Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- The nontriviality assumption in (23.1) is necessary on every nonempty
graph: the empty reading determines changes but misses a component. -/
theorem empty_determines_and_not_surjective [Nonempty V] (σ : VisibleAut V)
    (K : Type w) [Subsingleton K] :
    Determining (read σ K ∅) ∧ ¬ Function.Surjective (componentMap (∅ : Finset V)) := by
  refine ⟨determining_of_subsingleton σ K _, ?_⟩
  intro h
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨b, hb, _⟩ := (componentMap_surjective_iff _).mp h
    ((undirected V).connectedComponentMk a)
  exact Finset.notMem_empty b hb

/-- With no vertices, both component tests and both reading conditions hold for every K. -/
theorem empty_vertices [IsEmpty V] (σ : VisibleAut V) (K : Type w) (F : Finset V) :
    IsEmpty (undirected V).ConnectedComponent ∧ Function.Bijective (componentMap F) ∧
      Determining (read σ K F) := by
  have bij : Function.Bijective (componentMap F) :=
    ⟨fun {x} => isEmptyElim x, fun c => isEmptyElim c⟩
  exact ⟨inferInstance, bij, separates_of_surjective σ K bij.2, extends_of_injective σ K bij.1⟩

/-! ## Reading one finite set and reading all finite sets -/

/-- Construction 22.1 records the complete graph of each permutation in a chosen reading. -/
def readGraphs (σ : VisibleAut V) (K : Type w) (F : Finset V) (h : Change σ K) :
    Reconstruction.MapTable (fun _ : F => K) (fun _ => K) :=
  Reconstruction.MapTable.read fun a => (read σ K F h).val a

/-- A slot tests the actual internal output of the full state permutation. -/
theorem readGraphs_iff (σ : VisibleAut V) (K : Type w) (F : Finset V)
    (h : Change σ K) (a : F) (x y : K) :
    (readGraphs σ K F h).graph a x y ↔ (h.state (a.val, x)).2 = y := Iff.rfl

/-- The full graph presentation of the observed rows loses no information. -/
theorem readGraphs_eq_iff (σ : VisibleAut V) (K : Type w) (F : Finset V)
    (h g : Change σ K) :
    readGraphs σ K F h = readGraphs σ K F g ↔ read σ K F h = read σ K F g := by
  constructor
  · intro same
    refine Subtype.ext (funext fun a => Equiv.ext fun x => ?_)
    have hx : (readGraphs σ K F h).graph a x (h.perm a.val x) := rfl
    rw [same, readGraphs_iff] at hx
    exact hx.symm
  · intro same
    rw [readGraphs, readGraphs, same]

/-- Compatible tables of whole rows as in Section 23.2. Each finite part
must pass the induced-edge test, independently of the other parts. -/
abbrev AllReadings (V : Type u) [Quiver.{v} V] (K : Type w) :=
  {t : Reconstruction.Tables (fun _ : V => Equiv.Perm K) //
    ∀ F : Finset V, Coherent (inclusion F) (fun a => t.entry F a.val a.property)}

/-- In a compatible family the two endpoints of each edge occur together
in a finite table, so the assembled singleton rows commute with every operation. -/
theorem allReadings_coherent (t : AllReadings V K) :
    Coherent (Function.Embedding.refl V) t.val.value := by
  classical
  intro a b e
  have ha : a ∈ ({a,b} : Finset V) := by simp
  have hb : b ∈ ({a,b} : Finset V) := by simp
  rw [t.val.value_eq {a,b} a ha, t.val.value_eq {a,b} b hb]
  exact t.property {a,b} (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) e

namespace ThreePath

attribute [local instance] path

/-- Compatible restrictions alone do not suffice: a split across the first
edge cannot be the singleton values of a family of coherent finite readings. -/
theorem not_allReadings_split :
    ¬ ∃ t : AllReadings (Fin 3) Bool, t.val.value =
      fun a => if a = 0 then Equiv.refl Bool else Equiv.swap false true := by
  rintro ⟨t, eq⟩
  exact not_coherent_split (eq ▸ allReadings_coherent t)

end ThreePath

/-- Sections 23.1–23.3. Reading all finite supports recovers the global
changes without finiteness of the component set or nontriviality of K. -/
def allReadingsEquiv (σ : VisibleAut V) (K : Type w) : Change σ K ≃ AllReadings V K where
  toFun h := ⟨Reconstruction.Tables.read h.perm, fun _ {_ _} e => h.perm_edge e⟩
  invFun t := Change.ofPerm σ t.val.value (allReadings_coherent t)
  left_inv _ := Change.ext_perm fun _ => Equiv.ext fun _ => rfl
  right_inv t := Subtype.ext (Reconstruction.Tables.ext fun a =>
    Change.perm_ofPerm σ t.val.value (allReadings_coherent t) a)

/-- The equivalence with compatible families has exactly r as its projection at F. -/
theorem allReadingsEquiv_entry (σ : VisibleAut V) (K : Type w)
    (h : Change σ K) (F : Finset V) (a : F) :
    (allReadingsEquiv σ K h).val.entry F a.val a.property = (read σ K F h).val a := rfl

/-- With no edges a change over a fixed visible map is precisely an arbitrary
family of internal permutations, as used in Proposition 23.6. -/
def edgelessEquiv (σ : VisibleAut V) (K : Type w)
    (noEdges : ∀ a b : V, IsEmpty (a ⟶ b)) : Change σ K ≃ (V → Equiv.Perm K) where
  toFun := Change.perm
  invFun p := Change.ofPerm σ p fun {a b} e => ((noEdges a b).false e).elim
  left_inv _ := Change.ext_perm fun _ => Equiv.ext fun _ => rfl
  right_inv _ := funext fun _ => Equiv.ext fun _ => rfl

/-- The product classification for edge-free protocols is evaluation on each fiber. -/
theorem edgelessEquiv_apply (σ : VisibleAut V) (K : Type w)
    (noEdges : ∀ a b : V, IsEmpty (a ⟶ b)) (h : Change σ K) (a : V) (x : K) :
    edgelessEquiv σ K noEdges h a x = (h.state (a, x)).2 := rfl

/-- The inverse product classification acts on the total state by the specified
visible change and the chosen permutation on the original fiber. -/
theorem edgelessEquiv_symm_apply (σ : VisibleAut V) (K : Type w)
    (noEdges : ∀ a b : V, IsEmpty (a ⟶ b)) (p : V → Equiv.Perm K) (a : V) (x : K) :
    ((edgelessEquiv σ K noEdges).symm p).state (a, x) = (σ.vertex a, p a x) := rfl

/-! ## Finite support and finite encodings -/

/-- The caution after Theorem 23.1. An infinite internal state set contains
disjoint pairs indexed by ℕ. Swapping the pairs in an arbitrary subset
gives uncountably many possible values for a single vertex. -/
theorem uncountable_perm (K : Type w) [Infinite K] : Uncountable (Equiv.Perm K) := by
  classical
  let j := Equiv.boolProdNatEquivNat.toEmbedding.trans (Infinite.natEmbedding K)
  let i := Equiv.ofInjective j j.injective
  let p : Set ℕ → Equiv.Perm (Bool × ℕ) := fun s =>
    Equiv.prodCongrLeft fun n =>
      if n ∈ s then Equiv.swap false true else Equiv.refl Bool
  haveI : Uncountable (Set ℕ) := by
    constructor
    intro hc
    obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
    exact Function.cantor_injective f hf
  apply Function.Injective.uncountable (f := fun s => (p s).extendDomain i)
  intro s t h
  ext n
  have e := Equiv.congr_fun h (i (false, n))
  rw [Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image] at e
  have eq := i.injective (Subtype.ext e)
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp [p, hs, ht] at eq ⊢

/-- Section 23.1. For infinite K and even one observed vertex, any finite-word
decoder on a countable alphabet misses the reading of some actual change. -/
theorem missing_reading (σ : VisibleAut V) (K : Type w) [Infinite K]
    {F : Finset V} (hF : F.Nonempty) {Alphabet : Type z} [Countable Alphabet]
    (decode : List Alphabet → Table (inclusion F) K) :
    ∃ h : Change σ K, ∀ word, decode word ≠ read σ K F h := by
  obtain ⟨a, ha⟩ := hF
  haveI := uncountable_perm K
  have miss := not_surjective_countable_uncountable (fun word => (decode word).val ⟨a, ha⟩)
  obtain ⟨p, hp⟩ := not_forall.mp miss
  refine ⟨Change.const σ p, fun word hw => hp ⟨word, ?_⟩⟩
  exact (congrFun (congrArg Subtype.val hw) ⟨a, ha⟩).trans (Change.perm_const σ p a)

/-- Sampling finitely many internal points can miss an entire transposition.
This also applies to the reference fiber in the lens consequence of Theorem 23.1. -/
theorem not_separates_samples (K : Type w) [Infinite K] (S : Finset K) :
    ¬ Separates (fun p : Equiv.Perm K => fun x : S => p x) := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x S)
  rw [Finset.mem_insert, not_or] at hy
  intro hs
  have eq : Equiv.swap x y = Equiv.refl K := hs (funext fun a =>
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem a.property hx)
      (ne_of_mem_of_not_mem a.property hy.2))
  exact hy.1 (by simpa using Equiv.congr_fun eq x)

end Graph

end SHIGURE.FiniteDetermination
