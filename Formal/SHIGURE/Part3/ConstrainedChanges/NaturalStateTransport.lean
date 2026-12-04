import Formal.SHIGURE.Part3.ConstrainedChanges.StateTransport

/-! # Naturality of transported operations (Proposition 8.18)

## Implementation notes

Primitive partial operations are supplied on state functors, and their
coefficient compatibility is a separate generator-level predicate. All-word
naturality is a theorem, rather than a premise of the family definition.
A declaration restriction is expressed by typed word substitution; this
includes retaining a sublanguage and keeps exact partial domains.
The coefficient category has independent object and morphism universes, so
`CommAlgCat.{u} k` and `Under S` index the original `Type u` state functors
directly without lifting state sorts or their values.
-/

universe u b bh b' bh'

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Functor SHIGURE.SemanticChanges

variable (B : Type b) (V : Type u) [Category.{bh} B] [Quiver.{u} V]

/-- State functors and primitive partial operations over a coefficient category. -/
structure PartialSystemFamily where
  /-- The carrier at each retained state sort. -/
  State : V → B ⥤ Type u
  /-- Operations retain exact domains in every coefficient algebra. -/
  step {s t : V} (e : s ⟶ t) (b : B) : (State s).obj b → Part ((State t).obj b)

namespace PartialSystemFamily

variable {B V}

/-- Read a family at one coefficient algebra, using the Theorem 7.2 API. -/
def fiberSystem (A : PartialSystemFamily B V) (b : B) : PartialSystem V where
  State s := (A.State s).obj b
  step e := A.step e b

/-- Primitive naturality is the forward-domain and value condition on each
named generator. It does not assume any all-word conclusion. -/
def NaturalSteps (A : PartialSystemFamily B V) : Prop :=
  ∀ {b c : B} (f : b ⟶ c) {s t : V} (e : s ⟶ t)
    (x : (A.State s).obj b) (hx : (A.step e b x).Dom),
    ∃ hy : (A.step e c ((A.State s).map f x)).Dom,
      (A.State t).map f ((A.step e b x).get hx) =
        (A.step e c ((A.State s).map f x)).get hy

/-- The identity translation sends the written word to itself. -/
private theorem identity_word {s t : V} (w : Quiver.Path s t) :
    (WordTranslation.identity V).word w = w := by
  induction w with
  | nil => rfl
  | cons p e ih =>
    change ((WordTranslation.identity V).word p).comp (.cons .nil e) = .cons p e
    simp only [ih, Quiver.Path.comp_cons, Quiver.Path.comp_nil]

/-- Coefficient change maps the state at each original sort without relabeling the operation. -/
private def coefficientStateMap (A : PartialSystemFamily B V) {b c : B} (f : b ⟶ c) :
    StateMap (WordTranslation.identity V) (A.fiberSystem b) (A.fiberSystem c) where
  mapState s := (A.State s).map f

/-- The generator-level naturality hypothesis is exactly the simulation on these state maps. -/
private theorem coefficientStateMap_forward (A : PartialSystemFamily B V) (hn : A.NaturalSteps)
    {b c : B} (f : b ⟶ c) : ForwardSimulation (coefficientStateMap A f) := by
  intro s t e x hx
  simpa only [coefficientStateMap, WordTranslation.identity, Quiver.Hom.toPath,
    PartialSystem.run_cons, PartialSystem.run_nil, Part.bind_some] using hn f e x hx

/-- Apply Theorem 7.2 in membership form to avoid choosing translated domain witnesses. -/
private theorem run_mem_map (A : PartialSystemFamily B V) (hn : A.NaturalSteps)
    {b c : B} (f : b ⟶ c) {s t : V} (w : Quiver.Path s t)
    (x : (A.State s).obj b) (hx : ((A.fiberSystem b).run w x).Dom) :
    (A.State t).map f (((A.fiberSystem b).run w x).get hx) ∈
      (A.fiberSystem c).run w ((A.State s).map f x) := by
  have member := (Part.eq_get_iff_mem _).mp
    (run_value (coefficientStateMap A f) (coefficientStateMap_forward A hn f) w x hx)
  simpa only [identity_word, coefficientStateMap] using member

/-- Primitive naturality supplies coefficient naturality of all word domains. -/
theorem run_dom_map (A : PartialSystemFamily B V) (hn : A.NaturalSteps)
    {b c : B} (f : b ⟶ c) {s t : V} (w : Quiver.Path s t)
    (x : (A.State s).obj b) (hx : ((A.fiberSystem b).run w x).Dom) :
    ((A.fiberSystem c).run w ((A.State s).map f x)).Dom := by
  exact Part.dom_iff_mem.mpr ⟨_, run_mem_map A hn f w x hx⟩

/-- Primitive naturality supplies coefficient naturality of every word value. -/
theorem run_map (A : PartialSystemFamily B V) (hn : A.NaturalSteps)
    {b c : B} (f : b ⟶ c) {s t : V} (w : Quiver.Path s t)
    (x : (A.State s).obj b) (hx : ((A.fiberSystem b).run w x).Dom) :
    (A.State t).map f (((A.fiberSystem b).run w x).get hx) =
      ((A.fiberSystem c).run w ((A.State s).map f x)).get (A.run_dom_map hn f w x hx) := by
  exact (Part.eq_get_iff_mem _).mpr (run_mem_map A hn f w x hx)

/-- Coefficient change restricts all test algebras, not just a chosen point. -/
def precompose {B' : Type b'} [Category.{bh'} B'] (A : PartialSystemFamily B V)
    (F : B' ⥤ B) : PartialSystemFamily B' V where
  State s := F ⋙ A.State s
  step e b := A.step e (F.obj b)

/-- Restriction preserves every generator-level naturality equation. -/
theorem naturalSteps_precompose {B' : Type b'} [Category.{bh'} B']
    (A : PartialSystemFamily B V) (hn : A.NaturalSteps) (F : B' ⥤ B) :
    (A.precompose F).NaturalSteps := by
  intro b c f s t e x hx
  exact hn (F.map f) e x hx

/-- Declaration restriction retains a typed sublanguage with all its partial
executions; finite-word substitution allows derived retained operations too. -/
def restrict {V' : Type u} [Quiver.{u} V'] (A : PartialSystemFamily B V)
    (τ : WordTranslation V' V) : PartialSystemFamily B V' where
  State s := A.State (τ.onSort s)
  step e b := (A.fiberSystem b).run (τ.onEdge e)

/-- Restriction keeps the exact domain and value of each retained finite word. -/
theorem run_restrict {V' : Type u} [Quiver.{u} V'] (A : PartialSystemFamily B V)
    (τ : WordTranslation V' V) (b : B) {s t : V'} (w : Quiver.Path s t)
    (x : (A.State (τ.onSort s)).obj b) :
    ((A.restrict τ).fiberSystem b).run w x = (A.fiberSystem b).run (τ.word w) x := by
  induction w with
  | nil => rfl
  | cons p e ih =>
    change (((A.restrict τ).fiberSystem b).run p x).bind ((A.fiberSystem b).run (τ.onEdge e)) =
      (A.fiberSystem b).run ((τ.word p).comp (τ.onEdge e)) x
    rw [ih, PartialSystem.run_comp]

/-- The two restrictions commute on all states and partial operations. -/
theorem restrict_precompose {B' : Type b'} {V' : Type u} [Category.{bh'} B'] [Quiver.{u} V']
    (A : PartialSystemFamily B V) (F : B' ⥤ B) (τ : WordTranslation V' V) :
    (A.precompose F).restrict τ = (A.restrict τ).precompose F := rfl

end PartialSystemFamily

variable {B V} {W : Type u} [Quiver.{u} W]
  (τ : WordTranslation V W) (A : PartialSystemFamily B V) (A₀ : PartialSystemFamily B W)
  (D : V → B ⥤ Type u)
  (h : ∀ s, A.State s ⟶ A₀.State (τ.onSort s))
  (i : ∀ s, D s ⟶ A₀.State (τ.onSort s))

/-- Natural triangle-lift helper with no operation preservation condition on
the lift. The actual subset-domain family is obtained by `asStateTransport`
when i is a subfunctor; this helper also supports general base maps. -/
def NaturalTransport := ∀ s, Transport (h s) (i s)

/-- Read the underlying arbitrary state lift at one coefficient algebra. -/
def NaturalTransport.component (m : NaturalTransport τ A A₀ D h i) (b : B) (s : V) :
    (D s).obj b → (A.State s).obj b := (m s).map.app b

/-- The triangle's actual missing edge is natural at each sort. -/
private theorem naturalTransport_map (m : NaturalTransport τ A A₀ D h i)
    {b c : B} (f : b ⟶ c) (s : V) (x : (D s).obj b) :
    (A.State s).map f (m.component τ A A₀ D h i b s x) =
      m.component τ A A₀ D h i c s ((D s).map f x) :=
  ConcreteCategory.congr_hom ((m s).map.naturality f).symm x

/-- Proposition 8.18: transported execution remains defined under coefficient change. -/
theorem natural_transport_word_dom (m : NaturalTransport τ A A₀ D h i)
    (hn : A.NaturalSteps) {b c : B} (f : b ⟶ c) {s t : V}
    (w : Quiver.Path s t) (x : (D s).obj b)
    (hx : ((A.fiberSystem b).run w (m.component τ A A₀ D h i b s x)).Dom) :
    ((A.fiberSystem c).run w (m.component τ A A₀ D h i c s ((D s).map f x))).Dom := by
  rw [← naturalTransport_map τ A A₀ D h i m f s x]
  exact A.run_dom_map hn f w _ hx

/-- Proposition 8.18: the observed transported word is natural under every
coefficient map. Naturality of operations is imposed only on generators,
and observation naturality is exactly the input natural transformation. -/
theorem natural_transport_word_observation (m : NaturalTransport τ A A₀ D h i)
    (hn : A.NaturalSteps) (O : V → B ⥤ Type u) (o : ∀ s, A.State s ⟶ O s)
    {b c : B} (f : b ⟶ c) {s t : V} (w : Quiver.Path s t) (x : (D s).obj b)
    (hx : ((A.fiberSystem b).run w (m.component τ A A₀ D h i b s x)).Dom) :
    (O t).map f ((o t).app b (((A.fiberSystem b).run w (m.component τ A A₀ D h i b s x)).get hx)) =
      (o t).app c (((A.fiberSystem c).run w (m.component τ A A₀ D h i c s ((D s).map f x))).get
        (natural_transport_word_dom τ A A₀ D h i m hn f w x hx)) := by
  have member := (Part.eq_get_iff_mem _).mp (A.run_map hn f w _ hx)
  rw [naturalTransport_map τ A A₀ D h i m f s x] at member
  have computed := (Part.eq_get_iff_mem (natural_transport_word_dom τ A A₀ D h i m hn f w x hx)).mpr member
  exact (ConcreteCategory.congr_hom ((o t).naturality f).symm _).trans
    (congrArg (fun y => (o t).app c y) computed)

/-- Proposition 8.18: reindexing every coefficient algebra restricts a natural
transport and its complete triangle equations. -/
def NaturalTransport.precompose {B' : Type b'} [Category.{bh'} B']
    (m : NaturalTransport τ A A₀ D h i) (F : B' ⥤ B) :
    NaturalTransport τ (A.precompose F) (A₀.precompose F)
      (fun s => F ⋙ D s) (fun s => whiskerLeft F (h s)) (fun s => whiskerLeft F (i s)) :=
  fun s => (m s).precompose F

/-- A natural lift with genuine subfunctor domains is an object of the
main all-transports groupoid at each retained state sort. -/
def NaturalTransport.asStateTransport (m : NaturalTransport τ A A₀ D h i)
    (subdomain : ∀ s, Mono (i s)) (s : V) : StateTransportGroupoid (B ⥤ Type u) := by
  letI : Mono (i s) := subdomain s
  exact subsetTransportObj (h s) (i s) (m s)

/-- Subfunctor domains are exactly componentwise injective at every sort
and coefficient algebra; the state categories and sorts may be empty. -/
theorem natural_subdomain_iff_injective :
    (∀ s, Mono (i s)) ↔ ∀ s (b : B), Function.Injective ((i s).app b) := by
  exact ⟨fun hm s => (state_subfunctor_iff_injective (i s)).mp (hm s),
    fun hI s => (state_subfunctor_iff_injective (i s)).mpr (hI s)⟩

/-- The subset-domain embedding keeps the specified inclusion itself. -/
theorem NaturalTransport.asStateTransport_inclusion (m : NaturalTransport τ A A₀ D h i)
    (subdomain : ∀ s, Mono (i s)) (s : V) :
    (m.asStateTransport τ A A₀ D h i subdomain s).of.obj.inclusion = i s := rfl

/-- The natural transport and the corresponding moving-domain groupoid object
agree after precomposition by the coefficient indexing functor. For declaration
restriction by a word translation, see `PartialSystemFamily.restrict` and
`PartialSystemFamily.restrict_precompose`. -/
theorem NaturalTransport.asStateTransport_precompose {B' : Type b'} [Category.{bh'} B']
    (m : NaturalTransport τ A A₀ D h i) (subdomain : ∀ s, Mono (i s)) (F : B' ⥤ B) (s : V) :
    (restrictStateTransportGroupoid F).obj (m.asStateTransport τ A A₀ D h i subdomain s) =
      (m.precompose τ A A₀ D h i F).asStateTransport τ (A.precompose F) (A₀.precompose F)
        (fun s => F ⋙ D s) (fun s => whiskerLeft F (h s)) (fun s => whiskerLeft F (i s))
        (fun s => by letI := subdomain s; exact mono_transport_precompose (i s) F) s := by
  rfl

end SHIGURE.ConstrainedChanges
