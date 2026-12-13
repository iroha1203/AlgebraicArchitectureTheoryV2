import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.PFun
import Mathlib.LinearAlgebra.Isomorphisms
import Formal.SHIGURE.Part2.MinimalRing.Systems
import Formal.SHIGURE.Part3.QuotientsSymmetry.Congruences
import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialSystems

/-!
# Final behavior and reachable observation quotients

Construction 9.25 and Proposition 9.26 of Chapter 9, and the linear observation
quotient at the end of §9.8. The only common inputs are a small category of
paths modulo Laws and a family of observation sets. Observations carry no
assumed action of the path category.

## Implementation notes

A total model could be recorded as a functor `C ⥤ Type u` equipped with an
observation map at each sort. Recording states, action and observation maps
directly gives the same pointwise form for the total and partial quotient
constructions and their preserving maps. `TotalModel.toFunctor` provides
the mathlib categorical API for the underlying action.

Partial actions use `PFun`, so composition Laws include domains. The
partial final object records identity-containing, prefix-closed domains.
A domain consisting only of the identity is allowed at a source where
the identity has no nonidentity prefix. For instance, a nonidentity
involution must be defined at every state since its square is the identity.
-/

noncomputable section

open CategoryTheory

namespace SHIGURE.FinalBehavior

universe u v

variable {C : Type u} [Category.{u} C] (O : C → Type u)

/-- Construction 9.25: a total action with sortwise observations. -/
structure TotalModel where
  State : C → Type u
  act : ∀ {s t}, (s ⟶ t) → State s → State t
  act_id : ∀ s x, act (𝟙 s) x = x
  act_comp : ∀ {s t r} (f : s ⟶ t) (g : t ⟶ r) x,
    act (f ≫ g) x = act g (act f x)
  observe : ∀ s, State s → O s

variable {O}

/-- Operation- and observation-preserving maps, Construction 9.25. -/
@[ext]
structure TotalHom (A B : TotalModel O) where
  map : ∀ s, A.State s → B.State s
  natural : ∀ {s t} (f : s ⟶ t) x, map t (A.act f x) = B.act f (map s x)
  observation : ∀ s x, B.observe s (map s x) = A.observe s x

/-- The identity at each sort supplies the unit for total model maps in Construction 9.25, fixing
every observation. -/
def TotalHom.id (A : TotalModel O) : TotalHom A A where
  map _ := _root_.id
  natural _ _ := rfl
  observation _ _ := rfl

/-- In Construction 9.25 each map commutes with paths and preserves observations, so both equations
pass to sortwise composition. -/
def TotalHom.comp {A B D : TotalModel O} (f : TotalHom A B) (g : TotalHom B D) :
    TotalHom A D where
  map s := g.map s ∘ f.map s
  natural p x := by rw [Function.comp_apply, f.natural, g.natural]; rfl
  observation s x := by rw [Function.comp_apply, g.observation, f.observation]

/-- Construction 9.25 tests terminality among total actions with fixed observation sets and maps
preserving paths and observations. -/
instance : Category (TotalModel O) where
  Hom := TotalHom
  id := TotalHom.id
  comp := TotalHom.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Existing categorical API connection for the action presentation. -/
def TotalModel.toFunctor (A : TotalModel O) : C ⥤ Type u where
  obj := A.State
  map := A.act
  map_id s := funext (A.act_id s)
  map_comp f g := funext (A.act_comp f g)

/-- Underlying product of all future observations, Construction 9.25. -/
abbrev Omega (O : C → Type u) (s : C) := ∀ t : C, (s ⟶ t) → O t

/-- Total residual at a path: precomposition of the future path. -/
def residual {s t : C} (f : s ⟶ t) (b : Omega O s) : Omega O t :=
  fun r g => b r (f ≫ g)

/-- The final total model has no action on observation sets as an input. -/
def omegaModel : TotalModel O where
  State := Omega O
  act := residual
  act_id _ _ := by funext t f; simp [residual]
  act_comp _ _ _ := by funext t f; simp [residual, Category.assoc]
  observe s b := b s (𝟙 s)

/-- The action Laws in Construction 9.25 make observation after each path a morphism into the model
of residuals. -/
def behavior (A : TotalModel O) : A ⟶ omegaModel (O := O) where
  map s x t f := A.observe t (A.act f x)
  natural f x := by funext r g; exact congrArg (A.observe r) (A.act_comp f g x).symm
  observation s x := congrArg (A.observe s) (A.act_id s x)

/-- This coordinate rule for Construction 9.25 reduces comparison of behaviors along a typed path to
observed state values. -/
theorem behavior_apply (A : TotalModel O) {s t : C} (x : A.State s) (f : s ⟶ t) :
    (behavior A).map s x t f = A.observe t (A.act f x) := rfl

/-- Construction 9.25: every preserving map is the behavior map. -/
theorem total_hom_eq_behavior (A : TotalModel O) (f : A ⟶ omegaModel (O := O)) :
    f = behavior A := by
  apply TotalHom.ext
  funext s x t w
  have hn := congrArg (fun b : Omega O t => b t (𝟙 t)) (f.natural w x)
  change f.map t (A.act w x) t (𝟙 t) = f.map s x t (w ≫ 𝟙 t) at hn
  rw [Category.comp_id] at hn
  exact hn.symm.trans (f.observation t (A.act w x))

/-- Construction 9.25: terminality in mathlib's category-theoretic sense. -/
theorem omega_isTerminal : Nonempty (CategoryTheory.Limits.IsTerminal (omegaModel (O := O))) := by
  exact ⟨Limits.IsTerminal.ofUniqueHom behavior total_hom_eq_behavior⟩

/-- Terminality data for use with mathlib's limit API. `IsTerminal` is a
subsingleton data structure, so the preceding theorem states its existence. -/
def omegaTerminal : CategoryTheory.Limits.IsTerminal (omegaModel (O := O)) :=
  Classical.choice omega_isTerminal

/-- Construction 9.25: the kernel is exactly all-word observation equivalence. -/
theorem behavior_eq_iff (A : TotalModel O) {s : C} (x y : A.State s) :
    (behavior A).map s x = (behavior A).map s y ↔
      ∀ (t : C) (f : s ⟶ t), A.observe t (A.act f x) = A.observe t (A.act f y) := by
  exact ⟨fun e t w => congrFun (congrFun e t) w, fun e => funext fun t => funext (e t)⟩

/-- In a one-sort category the kernel formula is precisely equation (9.1). -/
theorem one_sort_behavior_eq_iff (A : TotalModel O) (s : C)
    (hs : ∀ t : C, t = s) (x y : A.State s) :
    (behavior A).map s x = (behavior A).map s y ↔
      ∀ f : s ⟶ s, A.observe s (A.act f x) = A.observe s (A.act f y) := by
  rw [behavior_eq_iff]
  exact ⟨fun h => h s, fun h t => by cases hs t; exact h⟩

/-- Restriction to one sort's endomorphism operations connects with §9.1. -/
def TotalModel.toUnarySystem (A : TotalModel O) (s : C) :
    SHIGURE.QuotientsSymmetry.UnarySystem (s ⟶ s) (O s) where
  State := A.State s
  operation := A.act
  observe := A.observe s

/-- Compose a one-sort list of operations in execution order for equation (9.1). -/
private def composeWord (s : C) : List (s ⟶ s) → (s ⟶ s)
  | [] => 𝟙 s
  | e :: w => e ≫ composeWord s w

/-- The one-sort unary action evaluates a list by the corresponding category arrow. -/
private theorem total_word_action (A : TotalModel O) (s : C) (w : List (s ⟶ s)) (x : A.State s) :
    (A.toUnarySystem s).word w x = A.act (composeWord s w) x := by
  induction w generalizing x with
  | nil => exact (A.act_id s x).symm
  | cons e w ih => exact (ih (A.act e x)).trans (A.act_comp e _ x).symm

/-- Construction 9.25 recovers the actual equation (9.1) API for one sort. -/
theorem one_sort_behavior_eq_observationCongruence (A : TotalModel O)
    (s : C) (hs : ∀ t : C, t = s) (x y : A.State s) :
    (behavior A).map s x = (behavior A).map s y ↔
      SHIGURE.QuotientsSymmetry.observationCongruence (A.toUnarySystem s) x y := by
  rw [one_sort_behavior_eq_iff A s hs]
  change _ ↔ ∀ w : List (s ⟶ s), A.observe s ((A.toUnarySystem s).word w x) =
    A.observe s ((A.toUnarySystem s).word w y)
  constructor
  · intro h w
    simpa only [total_word_action] using h (composeWord s w)
  · intro h f
    exact h [f]

/-- Partial actions impose their composition Laws as equalities of `PFun`. -/
structure PartialModel (O : C → Type u) where
  State : C → Type u
  act : ∀ {s t}, (s ⟶ t) → (State s →. State t)
  act_id : ∀ s, act (𝟙 s) = PFun.id _
  act_comp : ∀ {s t r} (f : s ⟶ t) (g : t ⟶ r),
    act (f ≫ g) = (act g).comp (act f)
  observe : ∀ s, State s → O s

/-- Equality after `Part.map` enforces both domain preservation and reflection. -/
@[ext]
structure PartialHom (A B : PartialModel O) where
  map : ∀ s, A.State s → B.State s
  natural : ∀ {s t} (f : s ⟶ t) x,
    (A.act f x).map (map t) = B.act f (map s x)
  observation : ∀ s x, B.observe s (map s x) = A.observe s x

/-- API consequence of the domain-sensitive morphism equation. -/
theorem PartialHom.dom_iff {A B : PartialModel O} (h : PartialHom A B)
    {s t : C} (f : s ⟶ t) (x : A.State s) :
    (A.act f x).Dom ↔ (B.act f (h.map s x)).Dom := by
  exact Iff.of_eq (congrArg Part.Dom (h.natural f x))

/-- The identity law for `Part.map` verifies naturality even for undefined paths in Construction
9.25. -/
theorem partial_id_natural (A : PartialModel O) {s t : C} (f : s ⟶ t)
    (x : A.State s) : (A.act f x).map id = A.act f x := by
  exact Part.map_id' (fun _ => rfl) _

/-- Composition compatibility for partial action morphisms. -/
theorem partial_comp_natural {A B D : PartialModel O}
    (f : PartialHom A B) (g : PartialHom B D) {s t : C} (p : s ⟶ t) (x : A.State s) :
    (A.act p x).map (g.map t ∘ f.map t) = D.act p (g.map s (f.map s x)) := by
  rw [← Part.map_map, f.natural, g.natural]

/-- In Construction 9.25 the sortwise identity fixes observations and leaves each partial result
intact, including its domain. -/
def PartialHom.id (A : PartialModel O) : PartialHom A A where
  map _ := _root_.id
  natural := partial_id_natural A
  observation _ _ := rfl

/-- The two `Part.map` equations compose to retain domain reflection for the partial model maps in
Construction 9.25. -/
def PartialHom.comp {A B D : PartialModel O} (f : PartialHom A B) (g : PartialHom B D) :
    PartialHom A D where
  map s := g.map s ∘ f.map s
  natural := partial_comp_natural f g
  observation s x := by rw [Function.comp_apply, g.observation, f.observation]

/-- In Construction 9.25 arrows into the terminal partial model must reflect domains, so they cannot
add executable paths. -/
instance : Category (PartialModel O) where
  Hom := PartialHom
  id := PartialHom.id
  comp := PartialHom.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Construction 9.25: prefix-closed, identity-containing partial behavior.
The fields are the stated data and closure axioms, rather than terminality or
realizability assumptions. -/
structure PartialOmega (O : C → Type u) (s : C) where
  domain : ∀ {t}, (s ⟶ t) → Prop
  id_mem : domain (𝟙 s)
  prefix_closed : ∀ {t r} (f : s ⟶ t) (g : t ⟶ r), domain (f ≫ g) → domain f
  value : ∀ {t} (f : s ⟶ t), domain f → O t

/-- Extensionality for partial behavior, including domains. -/
@[ext]
theorem PartialOmega.ext {s : C} {a b : PartialOmega O s}
    (hd : ∀ (t : C) (f : s ⟶ t), a.domain f ↔ b.domain f)
    (hv : ∀ (t : C) (f : s ⟶ t) (ha : a.domain f) (hb : b.domain f),
      a.value f ha = b.value f hb) : a = b := by
  cases a with
  | mk da ia pa va =>
    cases b with
    | mk db ib pb vb =>
      have e : @da = @db := funext fun t => funext fun f => propext (hd t f)
      cases e
      have v : @va = @vb := funext fun t => funext fun f => funext fun h => hv t f h h
      cases v
      rfl

/-- In Construction 9.25 executability of the chosen prefix supplies the empty continuation required
for a residual. -/
theorem partial_residual_id {s t : C} (b : PartialOmega O s)
    (f : s ⟶ t) (hf : b.domain f) : b.domain (f ≫ 𝟙 t) := by
  simpa only [Category.comp_id] using hf

/-- Associativity lets the original prefix closure in Construction 9.25 remove the last step of a
residual path. -/
theorem partial_residual_prefix {s t : C} (b : PartialOmega O s) (f : s ⟶ t)
    {r q : C} (g : t ⟶ r) (h : r ⟶ q) :
    b.domain (f ≫ (g ≫ h)) → b.domain (f ≫ g) := by
  intro hfg
  exact b.prefix_closed (f ≫ g) h (by simpa only [Category.assoc] using hfg)

/-- For an enabled path in Construction 9.25, precomposition gives the domain and observations of
the residual behavior. -/
def partialResidual {s t : C} (b : PartialOmega O s)
    (f : s ⟶ t) (hf : b.domain f) : PartialOmega O t where
  domain g := b.domain (f ≫ g)
  id_mem := partial_residual_id b f hf
  prefix_closed := partial_residual_prefix b f
  value g hg := b.value (f ≫ g) hg

/-- Residual partial function; its domain is exactly membership in `D`. -/
def partialOmegaAct {s t : C} (f : s ⟶ t) : PartialOmega O s →. PartialOmega O t :=
  fun b => ⟨b.domain f, fun hf => partialResidual b f hf⟩

/-- Equal paths have the same value in a partial behavior for either proof of definedness. -/
private theorem path_value_congr {s t : C} (b : PartialOmega O s) {f g : s ⟶ t}
    (e : f = g) (hf : b.domain f) (hg : b.domain g) : b.value f hf = b.value g hg := by
  cases e
  rfl

/-- Transporting an enabled path through equality of partial behaviors preserves its value. -/
private theorem same_value {s t : C} {a b : PartialOmega O s} (e : a = b)
    (f : s ⟶ t) (ha : a.domain f) (hb : b.domain f) : a.value f ha = b.value f hb := by
  cases e
  rfl

/-- Taking the residual at the identity preserves both the domain and the observed values. -/
private theorem residual_id {s : C} (b : PartialOmega O s) (h : b.domain (𝟙 s)) :
    partialResidual b (𝟙 s) h = b := by
  apply PartialOmega.ext
  · intro t g
    change b.domain (𝟙 s ≫ g) ↔ b.domain g
    rw [Category.id_comp]
  · intro t g
    exact path_value_congr b (Category.id_comp g)

/-- Two enabled residuals give the same partial behavior as the composite path. -/
private theorem residual_comp {s t r : C} (b : PartialOmega O s)
    (f : s ⟶ t) (g : t ⟶ r) (hf : b.domain f) (h : b.domain (f ≫ g)) :
    partialResidual b (f ≫ g) h = partialResidual (partialResidual b f hf) g h := by
  apply PartialOmega.ext
  · intro q k
    change b.domain ((f ≫ g) ≫ k) ↔ b.domain (f ≫ g ≫ k)
    rw [Category.assoc]
  · intro q k
    exact path_value_congr b (Category.assoc f g k)

/-- Identity Law for the concrete partial residual action. -/
theorem partialOmegaAct_id (s : C) : partialOmegaAct (O := O) (𝟙 s) = PFun.id _ := by
  funext b
  apply Part.ext' ⟨fun _ => trivial, fun _ => b.id_mem⟩
  intro h _
  exact residual_id b h

/-- Composition Law for the concrete partial residual action, including domains. -/
theorem partialOmegaAct_comp {s t r : C} (f : s ⟶ t) (g : t ⟶ r) :
    partialOmegaAct (O := O) (f ≫ g) = (partialOmegaAct g).comp (partialOmegaAct f) := by
  funext b
  apply Part.ext'
  · change b.domain (f ≫ g) ↔ ∃ hf : b.domain f, b.domain (f ≫ g)
    exact ⟨fun h => ⟨b.prefix_closed f g h, h⟩, fun h => h.2⟩
  · intro h k
    exact residual_comp b f g k.1 h

/-- Construction 9.25 uses residuals as partial operations and the required empty path to read the
current observation. -/
def partialOmegaModel : PartialModel O where
  State := PartialOmega O
  act := partialOmegaAct
  act_id := partialOmegaAct_id
  act_comp := partialOmegaAct_comp
  observe _ b := b.value _ b.id_mem

/-- Definedness of the empty path in every partial model. -/
theorem partial_act_id_dom (A : PartialModel O) (s : C) (x : A.State s) :
    (A.act (𝟙 s) x).Dom := by
  rw [A.act_id]
  exact True.intro

/-- Partial action Laws imply prefix closure without additional assumptions. -/
theorem partial_act_prefix (A : PartialModel O) {s t r : C}
    (f : s ⟶ t) (g : t ⟶ r) (x : A.State s) :
    (A.act (f ≫ g) x).Dom → (A.act f x).Dom := by
  rw [A.act_comp]
  exact Part.Dom.of_bind

/-- The actual domain and observed values generated from a partial state. -/
def partialBehaviorState (A : PartialModel O) {s : C} (x : A.State s) : PartialOmega O s where
  domain f := (A.act f x).Dom
  id_mem := partial_act_id_dom A s x
  prefix_closed f g := partial_act_prefix A f g x
  value f hf := A.observe _ ((A.act f x).get hf)

/-- Once the first path is enabled, execution of the composite equals execution from its result. -/
private theorem act_after_get (A : PartialModel O) {s t r : C} (f : s ⟶ t) (g : t ⟶ r)
    (x : A.State s) (hf : (A.act f x).Dom) :
    A.act (f ≫ g) x = A.act g ((A.act f x).get hf) := by
  rw [A.act_comp, PFun.comp_apply, hf.bind]

/-- Domain-sensitive naturality of the generated behavior. -/
theorem partialBehaviorState_natural (A : PartialModel O) {s t : C}
    (f : s ⟶ t) (x : A.State s) :
    (A.act f x).map (partialBehaviorState A) =
      partialOmegaAct f (partialBehaviorState A x) := by
  refine Part.ext' ?_ ?_
  · rfl
  intro hf _
  apply PartialOmega.ext
  · intro r g
    change (A.act g ((A.act f x).get hf)).Dom ↔ (A.act (f ≫ g) x).Dom
    rw [act_after_get A f g x hf]
  · intro r g ha hb
    apply congrArg (A.observe r)
    exact Part.get_eq_get_of_eq _ ha (act_after_get A f g x hf).symm

/-- Observation compatibility of generated partial behavior. -/
theorem partialBehaviorState_observation (A : PartialModel O) (s : C) (x : A.State s) :
    (partialOmegaModel (O := O)).observe s (partialBehaviorState A x) = A.observe s x := by
  apply congrArg (A.observe s)
  apply Part.get_eq_of_mem
  rw [A.act_id]
  exact Part.mem_some x

/-- Construction 9.25: canonical domain-preserving and reflecting behavior map. -/
def partialBehavior (A : PartialModel O) : A ⟶ partialOmegaModel (O := O) where
  map _ := partialBehaviorState A
  natural := partialBehaviorState_natural A
  observation := partialBehaviorState_observation A

/-- Partial behavior is the unique domain-reflecting preserving map. -/
theorem partial_hom_eq_behavior (A : PartialModel O)
    (f : A ⟶ partialOmegaModel (O := O)) : f = partialBehavior A := by
  apply PartialHom.ext
  funext s x
  apply PartialOmega.ext
  · intro t w
    exact (PartialHom.dom_iff f w x).symm
  · intro t w hf hx
    let y := (A.act w x).get hx
    have hy : f.map t y ∈ (partialOmegaModel (O := O)).act w (f.map s x) := by
      rw [← f.natural]
      exact Part.mem_map (f.map t) (Part.get_mem hx)
    have he : partialResidual (f.map s x) w hf = f.map t y := Part.get_eq_of_mem hy hf
    have ho := congrArg (fun b : PartialOmega O t => b.value (𝟙 t) b.id_mem) he
    exact ((path_value_congr (f.map s x) (Category.comp_id w).symm _ _).trans ho).trans
      (f.observation t y)

/-- Partial finality expressed through mathlib `IsTerminal`. -/
theorem partialOmega_isTerminal :
    Nonempty (CategoryTheory.Limits.IsTerminal (partialOmegaModel (O := O))) := by
  exact ⟨Limits.IsTerminal.ofUniqueHom partialBehavior partial_hom_eq_behavior⟩

/-- Terminality data for the category of partial models. -/
def partialOmegaTerminal : CategoryTheory.Limits.IsTerminal (partialOmegaModel (O := O)) :=
  Classical.choice partialOmega_isTerminal

/-- Undefinedness is recorded separately from every defined observation value. -/
def totalizedObservation (A : PartialModel O) {s t : C} (f : s ⟶ t) (x : A.State s) :
    Option (O t) := by
  classical
  exact if h : (A.act f x).Dom then some (A.observe t ((A.act f x).get h)) else none

/-- Construction 9.25: the kernel equals the separated-undefined totalization
observation equivalence of Construction 9.19. -/
theorem partial_behavior_eq_iff_totalized (A : PartialModel O) {s : C}
    (x y : A.State s) :
    (partialBehavior A).map s x = (partialBehavior A).map s y ↔
      ∀ (t : C) (f : s ⟶ t), totalizedObservation A f x = totalizedObservation A f y := by
  classical
  constructor
  · intro e t f
    exact congrArg (fun b : PartialOmega O s =>
      if hf : b.domain f then some (b.value f hf) else none) e
  · intro e
    apply PartialOmega.ext
    · intro t f
      change (A.act f x).Dom ↔ (A.act f y).Dom
      have he := e t f
      by_cases hx : (A.act f x).Dom <;> by_cases hy : (A.act f y).Dom <;>
        simp [totalizedObservation, hx, hy] at he ⊢
    · intro t f hx hy
      change (A.act f x).Dom at hx
      change (A.act f y).Dom at hy
      have he := e t f
      rw [totalizedObservation, dif_pos hx, totalizedObservation, dif_pos hy] at he
      exact Option.some.inj he

/-- Explicit domain-and-value form of the partial behavior kernel. -/
theorem partial_behavior_eq_iff (A : PartialModel O) {s : C} (x y : A.State s) :
    (partialBehavior A).map s x = (partialBehavior A).map s y ↔
      (∀ (t : C) (f : s ⟶ t), (A.act f x).Dom ↔ (A.act f y).Dom) ∧
      (∀ (t : C) (f : s ⟶ t) (hx : (A.act f x).Dom) (hy : (A.act f y).Dom),
        A.observe t ((A.act f x).get hx) = A.observe t ((A.act f y).get hy)) := by
  constructor
  · intro e
    exact ⟨fun t f => Iff.of_eq (congrArg (fun b : PartialOmega O s => b.domain f) e),
      fun t f hx hy => same_value e f hx hy⟩
  · rintro ⟨hd, hv⟩
    exact PartialOmega.ext hd hv

/-- One-sort restriction to the actual Construction 9.19 partial-system API. -/
def PartialModel.toPartialUnarySystem (A : PartialModel O) (s : C) :
    SHIGURE.QuotientsSymmetry.PartialUnarySystem (s ⟶ s) (O s) where
  State := A.State s
  operation := A.act
  observe := A.observe s

/-- The undefined-separated observation used above is exactly Construction 9.19's
observation of its totalized operation. -/
theorem totalizedObservation_eq_construction_9_19 (A : PartialModel O)
    (s : C) (f : s ⟶ s) (x : A.State s) :
    totalizedObservation A f x =
      (A.toPartialUnarySystem s).totalObserve
        ((A.toPartialUnarySystem s).totalOperation f (some x)) := by
  classical
  change _ = Option.map (A.observe s) ((A.act f x).toOption)
  by_cases hf : (A.act f x).Dom
  · rw [Part.Dom.toOption hf, totalizedObservation, dif_pos hf]; rfl
  · rw [Part.toOption_eq_none_iff.mpr hf, totalizedObservation, dif_neg hf]; rfl

/-- A one-sort list evaluated as partial operations has the same domain and value as its path. -/
private theorem partial_word_action (A : PartialModel O) (s : C) (w : List (s ⟶ s))
    (x : A.State s) : (A.toPartialUnarySystem s).run w x = A.act (composeWord s w) x := by
  induction w generalizing x with
  | nil => rw [composeWord, A.act_id]; rfl
  | cons e w ih =>
    change (A.act e x).bind ((A.toPartialUnarySystem s).run w) = A.act (e ≫ composeWord s w) x
    rw [funext ih, A.act_comp]; rfl

/-- The separated totalization reads the observed result of the composite partial path. -/
private theorem word_observation (A : PartialModel O) (s : C) (w : List (s ⟶ s)) (x : A.State s) :
    (A.toPartialUnarySystem s).totalObserve ((A.toPartialUnarySystem s).totalRun w (some x)) =
      totalizedObservation A (composeWord s w) x := by
  classical
  rw [SHIGURE.QuotientsSymmetry.PartialUnarySystem.totalRun_eq_toOption,
    totalizedObservation_eq_construction_9_19]
  change Option.map (A.observe s) _ = Option.map (A.observe s) _
  congr 1
  simp only [partial_word_action]
  rfl

/-- The partial behavior kernel recovers Construction 9.19's all-word
observation equality in a one-sort category. -/
theorem one_sort_partial_behavior_eq_totalized_words (A : PartialModel O)
    (s : C) (hs : ∀ t : C, t = s) (x y : A.State s) :
    (partialBehavior A).map s x = (partialBehavior A).map s y ↔
      ∀ w : List (s ⟶ s),
        (A.toPartialUnarySystem s).totalObserve ((A.toPartialUnarySystem s).totalRun w (some x)) =
        (A.toPartialUnarySystem s).totalObserve ((A.toPartialUnarySystem s).totalRun w (some y)) := by
  classical
  rw [partial_behavior_eq_iff_totalized]
  constructor
  · intro e w
    rw [word_observation A s w x, word_observation A s w y]
    exact e s _
  · intro e t
    cases hs t
    intro f
    rw [totalizedObservation_eq_construction_9_19, totalizedObservation_eq_construction_9_19]
    exact e [f]

section Reachability

variable (I : C → Type u)

/-- Proposition 9.26: the total word model before observation identification. -/
def wordModel (h : ∀ s, I s → Omega O s) : TotalModel O where
  State t := Σ s, I s × (s ⟶ t)
  act f a := ⟨a.1, a.2.1, a.2.2 ≫ f⟩
  act_id _ _ := by simp
  act_comp _ _ _ := by simp [Category.assoc]
  observe t a := h a.1 a.2.1 t a.2.2

/-- Proposition 9.26 pairs each name with its identity path so word evaluation begins at the
designated state. -/
def wordInitial (h : ∀ s, I s → Omega O s) (s : C) (a : I s) :
    (wordModel I h).State s := ⟨s, a, 𝟙 s⟩

/-- Evaluation from words to any realizing total model. -/
def reach (A : TotalModel O) (i : ∀ s, I s → A.State s) (t : C)
    (a : Σ s, I s × (s ⟶ t)) : A.State t := A.act a.2.2 (i a.1 a.2.1)

/-- The fixed minimal behavior carrier is the set of all residuals of initials. -/
def reachableBehaviors (h : ∀ s, I s → Omega O s) (t : C) : Set (Omega O t) :=
  {b | ∃ (s : C) (a : I s) (w : s ⟶ t), residual w (h s a) = b}

/-- Residual image closure, needed to form the actual submodel. -/
theorem reachableBehaviors_closed (h : ∀ s, I s → Omega O s) {s t : C}
    (f : s ⟶ t) {b : Omega O s} (hb : reachableBehaviors I h s b) :
    reachableBehaviors I h t (residual f b) := by
  obtain ⟨r,a,w,rfl⟩ := hb
  exact ⟨r, a, w ≫ f, (omegaModel (O := O)).act_comp w f (h r a)⟩

/-- Proposition 9.26: the total minimal image model `M_h`. -/
def minimalModel (h : ∀ s, I s → Omega O s) : TotalModel O where
  State t := reachableBehaviors I h t
  act f b := ⟨residual f b.1, reachableBehaviors_closed I h f b.2⟩
  act_id s b := by apply Subtype.ext; exact (omegaModel (O := O)).act_id s b.1
  act_comp f g b := by apply Subtype.ext; exact (omegaModel (O := O)).act_comp f g b.1
  observe s b := b.1 s (𝟙 s)

/-- Every specified initial behavior lies in its reachable image. -/
theorem initial_mem_reachable (h : ∀ s, I s → Omega O s) (s : C) (a : I s) :
    reachableBehaviors I h s (h s a) := by
  exact ⟨s, a, 𝟙 s, (omegaModel (O := O)).act_id s _⟩

/-- Taking the residual along the identity places each prescribed behavior among the named states of
Proposition 9.26. -/
def minimalInitial (h : ∀ s, I s → Omega O s) (s : C) (a : I s) :
    (minimalModel I h).State s := ⟨h s a, initial_mem_reachable I h s a⟩

/-- Reachability is the stated generation condition in Proposition 9.26. -/
def TotalReachable (A : TotalModel O) (i : ∀ s, I s → A.State s) : Prop :=
  ∀ (t : C) (x : A.State t), ∃ (s : C) (a : I s) (w : s ⟶ t), A.act w (i s a) = x

/-- Proposition 9.26 fixes each name's entire behavior so evaluation of words preserves the
prescribed observations. -/
def TotalRealizes (A : TotalModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → Omega O s) : Prop :=
  ∀ s a, (behavior A).map s (i s a) = h s a

/-- Evaluation is a preserving map from the word model. -/
theorem reach_is_morphism (A : TotalModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → Omega O s) (hi : TotalRealizes I A i h) :
    ∃ f : wordModel I h ⟶ A, ∀ t a, f.map t a = reach I A i t a := by
  refine ⟨⟨reach I A i, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro s t f a
    exact A.act_comp a.2.2 f _
  · intro s a
    exact congrFun (congrFun (hi _ _) s) a.2.2

/-- The reachable carrier is the image of evaluation from the word model. -/
def reachableStates (A : TotalModel O) (i : ∀ s, I s → A.State s) (t : C) : Set (A.State t) :=
  Set.range (reach I A i t)

/-- The behavior image of reachable total states is exactly the residual image of the named behaviors. -/
private theorem total_image_eq (A : TotalModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → Omega O s) (hi : TotalRealizes I A i h) (t : C) :
    Set.range (fun x : reachableStates I A i t => (behavior A).map t x.1) = reachableBehaviors I h t := by
  have eval (s : C) (a : I s) (w : s ⟶ t) :
      (behavior A).map t (A.act w (i s a)) = residual w (h s a) :=
    ((behavior A).natural w _).trans (congrArg (residual w) (hi s a))
  ext b
  constructor
  · rintro ⟨⟨_,⟨s,a,w⟩,rfl⟩,rfl⟩
    exact ⟨s,a,w,(eval s a w).symm⟩
  · rintro ⟨s,a,w,rfl⟩
    exact ⟨⟨_,⟨⟨s,a,w⟩,rfl⟩⟩, eval s a w⟩

/-- Proposition 9.26: quotient of the reachable part by exactly behavior equality. -/
theorem total_reachable_quotient_equiv (A : TotalModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → Omega O s)
    (hi : TotalRealizes I A i h) (t : C) :
    Nonempty (Quotient (Setoid.ker (fun x : reachableStates I A i t =>
      (behavior A).map t x.1)) ≃ (minimalModel I h).State t) := by
  exact ⟨(Setoid.quotientKerEquivRange _).trans
    (Equiv.setCongr (total_image_eq I A i h hi t))⟩

/-- The minimal image is generated by its named states. -/
theorem minimalModel_reachable (h : ∀ s, I s → Omega O s) :
    TotalReachable I (minimalModel I h) (minimalInitial I h) := by
  intro t b
  obtain ⟨s, a, w, hw⟩ := b.2
  exact ⟨s, a, w, Subtype.ext hw⟩

/-- Reading all paths from a state of the minimal total model returns its underlying behavior. -/
private theorem minimal_behavior_val (h : ∀ s, I s → Omega O s) (s : C)
    (x : (minimalModel I h).State s) : (behavior (minimalModel I h)).map s x = x.1 := by
  funext t f
  change x.1 t (f ≫ 𝟙 t) = x.1 t f
  rw [Category.comp_id]

/-- The minimal total image realizes the prescribed initial behavior. -/
theorem minimalModel_realizes (h : ∀ s, I s → Omega O s) :
    TotalRealizes I (minimalModel I h) (minimalInitial I h) h := by
  intro s a
  exact minimal_behavior_val I h s _

/-- The word-to-realization-to-behavior composite is the prescribed residual. -/
theorem reach_behavior_eq_residual (A : TotalModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → Omega O s) (hi : TotalRealizes I A i h)
    (t : C) (a : Σ s, I s × (s ⟶ t)) :
    (behavior A).map t (reach I A i t a) = residual a.2.2 (h a.1 a.2.1) := by
  exact ((behavior A).natural a.2.2 _).trans (congrArg (residual a.2.2) (hi _ _))

/-- For Proposition 9.26, behavior on the total residual image is the subtype inclusion, giving
separation at each sort. -/
theorem minimalModel_behavior_injective (h : ∀ s, I s → Omega O s) (t : C) :
    Function.Injective ((behavior (minimalModel I h)).map t) := by
  intro x y e
  exact Subtype.ext (((minimal_behavior_val I h t x).symm.trans e).trans (minimal_behavior_val I h t y))

/-- A sortwise bijective morphism of total models has an operation- and observation-preserving inverse. -/
private def totalIso {A B : TotalModel O} (f : A ⟶ B) (hf : ∀ s, Function.Bijective (f.map s)) :
    A ≅ B := by
  let e (s : C) := Equiv.ofBijective (f.map s) (hf s)
  refine ⟨f, ⟨fun s => (e s).symm, ?_, ?_⟩, ?_, ?_⟩
  · intro s t w x
    apply (e t).injective
    exact ((e t).apply_symm_apply _).trans ((f.natural w _).trans
      (congrArg (B.act w) ((e s).apply_symm_apply x))).symm
  · intro s x
    exact (f.observation s _).symm.trans (congrArg (B.observe s) ((e s).apply_symm_apply x))
  · apply TotalHom.ext
    funext s x
    exact (e s).symm_apply_apply x
  · apply TotalHom.ext
    funext s x
    exact (e s).apply_symm_apply x

/-- Proposition 9.26: a reachable separated realization has exactly one
initial-state-preserving model isomorphism to `M_h`. -/
theorem total_minimal_unique (A : TotalModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → Omega O s) (hi : TotalRealizes I A i h)
    (hr : TotalReachable I A i)
    (hs : ∀ t, Function.Injective ((behavior A).map t)) :
    ∃! e : A ≅ minimalModel I h, ∀ s a, e.hom.map s (i s a) = minimalInitial I h s a := by
  have himg (t : C) : Set.range ((behavior A).map t) = reachableBehaviors I h t := by
    rw [← total_image_eq I A i h hi t]
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨s,a,w,hw⟩ := hr t x
      exact ⟨⟨x, ⟨⟨s,a,w⟩,hw⟩⟩,rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1,rfl⟩
  let j (t : C) : A.State t → (minimalModel I h).State t := fun x =>
    ⟨(behavior A).map t x, himg t ▸ Set.mem_range_self x⟩
  let f : A ⟶ minimalModel I h :=
    ⟨j, fun w x => Subtype.ext ((behavior A).natural w x), fun s x => (behavior A).observation s x⟩
  have bij (s : C) : Function.Bijective (j s) := by
    refine ⟨fun x y e => hs s (congrArg Subtype.val e), ?_⟩
    intro b
    have hb : b.1 ∈ Set.range ((behavior A).map s) := by rw [himg]; exact b.2
    obtain ⟨x,hx⟩ := hb
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨totalIso f bij, fun s a => Subtype.ext (hi s a), ?_⟩
  intro e he
  apply Iso.ext
  apply TotalHom.ext
  funext t x
  obtain ⟨s,a,w,rfl⟩ := hr t x
  calc
    e.hom.map t (A.act w (i s a)) = (minimalModel I h).act w (e.hom.map s (i s a)) :=
      e.hom.natural w _
    _ = (minimalModel I h).act w (minimalInitial I h s a) := congrArg _ (he s a)
    _ = (minimalModel I h).act w (f.map s (i s a)) := congrArg _ (Subtype.ext (hi s a).symm)
    _ = f.map t (A.act w (i s a)) := (f.natural w _).symm

/-- Partial words contain only paths enabled by the initial behavior. -/
abbrev PartialWord (h : ∀ s, I s → PartialOmega O s) (t : C) :=
  Σ s, Σ a : I s, {w : s ⟶ t // (h s a).domain w}

/-- Partial word operation uses the whole extended-path domain. -/
def partialWordAct (h : ∀ s, I s → PartialOmega O s) {s t : C} (f : s ⟶ t) :
    PartialWord I h s →. PartialWord I h t := fun a =>
  ⟨(h a.1 a.2.1).domain (a.2.2.1 ≫ f), fun hf => ⟨a.1, a.2.1, a.2.2.1 ≫ f, hf⟩⟩

/-- The stored executability of each word in Proposition 9.26 makes extension by the identity
everywhere defined. -/
theorem partialWordAct_id (h : ∀ s, I s → PartialOmega O s) (s : C) :
    partialWordAct I h (𝟙 s) = PFun.id _ := by
  funext a
  refine Part.ext' ⟨fun _ => trivial, fun _ => ?_⟩ ?_
  · change (h a.1 a.2.1).domain (a.2.2.1 ≫ 𝟙 s)
    simpa only [Category.comp_id] using a.2.2.2
  intro _ _
  rcases a with ⟨t, b, w, hw⟩
  change (⟨t,b, w ≫ 𝟙 s,_⟩ : PartialWord I h s) = ⟨t,b,w,hw⟩
  simp only [Category.comp_id]

/-- Composition on partial words includes equality of enabled domains. -/
theorem partialWordAct_comp (h : ∀ s, I s → PartialOmega O s) {s t r : C}
    (f : s ⟶ t) (g : t ⟶ r) :
    partialWordAct I h (f ≫ g) = (partialWordAct I h g).comp (partialWordAct I h f) := by
  funext a
  rcases a with ⟨v,b,w,hw⟩
  apply Part.ext'
  · change (h v b).domain (w ≫ f ≫ g) ↔ ∃ _ : (h v b).domain (w ≫ f), (h v b).domain ((w ≫ f) ≫ g)
    rw [Category.assoc]
    exact ⟨fun k => ⟨(h v b).prefix_closed (w ≫ f) g (by simpa only [Category.assoc] using k), k⟩,
      fun k => k.2⟩
  · intro _ _
    change (⟨v,b,w ≫ f ≫ g,_⟩ : PartialWord I h r) = ⟨v,b,(w ≫ f) ≫ g,_⟩
    simp only [Category.assoc]

/-- Proposition 9.26: partial word model with exactly the allowed words. -/
def partialWordModel (h : ∀ s, I s → PartialOmega O s) : PartialModel O where
  State := PartialWord I h
  act := partialWordAct I h
  act_id := partialWordAct_id I h
  act_comp := partialWordAct_comp I h
  observe _ a := (h a.1 a.2.1).value a.2.2.1 a.2.2.2

/-- Every prescribed partial behavior contains the identity, so each name starts with an executable
word in Proposition 9.26. -/
def partialWordInitial (h : ∀ s, I s → PartialOmega O s) (s : C) (a : I s) :
    (partialWordModel I h).State s := ⟨s, a, 𝟙 s, (h s a).id_mem⟩

/-- Partial reachability uses membership in the actual partial path action. -/
def PartialReachable (A : PartialModel O) (i : ∀ s, I s → A.State s) : Prop :=
  ∀ (t : C) (x : A.State t), ∃ (s : C) (a : I s) (w : s ⟶ t), x ∈ A.act w (i s a)

/-- Partial realization fixes complete domains and observed values. -/
def PartialRealizes (A : PartialModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → PartialOmega O s) : Prop :=
  ∀ s a, (partialBehavior A).map s (i s a) = h s a

/-- The partial minimal carrier consists of all enabled residuals. -/
def partialReachableBehaviors (h : ∀ s, I s → PartialOmega O s) (t : C) : Set (PartialOmega O t) :=
  {b | ∃ (s : C) (a : I s) (w : s ⟶ t) (hw : (h s a).domain w), partialResidual (h s a) w hw = b}

/-- Closure of the partial image under every enabled operation. -/
theorem partial_reachable_closed (h : ∀ s, I s → PartialOmega O s) {s t : C}
    (f : s ⟶ t) (b : partialReachableBehaviors I h s) (hf : b.1.domain f) :
    partialReachableBehaviors I h t (partialResidual b.1 f hf) := by
  rcases b with ⟨b, v,a,w,hw,rfl⟩
  exact ⟨v,a,w ≫ f,hf,residual_comp _ w f hw hf⟩

/-- Proposition 9.26 restricts the residual action to reachable behaviors since any enabled
continuation extends the witnessing word. -/
def partialMinimalAct (h : ∀ s, I s → PartialOmega O s) {s t : C} (f : s ⟶ t) :
    partialReachableBehaviors I h s →. partialReachableBehaviors I h t := fun b =>
  ⟨b.1.domain f, fun hf => ⟨partialResidual b.1 f hf, partial_reachable_closed I h f b hf⟩⟩

/-- In Proposition 9.26 the empty path belongs to every residual domain and fixes its behavior,
giving the minimal model unit. -/
theorem partialMinimalAct_id (h : ∀ s, I s → PartialOmega O s) (s : C) :
    partialMinimalAct I h (𝟙 s) = PFun.id _ := by
  funext b
  apply Part.ext' ⟨fun _ => trivial, fun _ => b.1.id_mem⟩
  intro h _
  exact Subtype.ext (residual_id _ h)

/-- Prefix closure gives equal domains and iterated residuals give equal values for composition in
Proposition 9.26. -/
theorem partialMinimalAct_comp (h : ∀ s, I s → PartialOmega O s) {s t r : C}
    (f : s ⟶ t) (g : t ⟶ r) :
    partialMinimalAct I h (f ≫ g) = (partialMinimalAct I h g).comp (partialMinimalAct I h f) := by
  funext b
  apply Part.ext'
  · change b.1.domain (f ≫ g) ↔ ∃ _ : b.1.domain f, b.1.domain (f ≫ g)
    exact ⟨fun k => ⟨b.1.prefix_closed f g k, k⟩, fun k => k.2⟩
  · intro h k
    exact Subtype.ext (residual_comp _ f g k.1 h)

/-- Proposition 9.26: the fixed partial minimal image model `M_h`. -/
def partialMinimalModel (h : ∀ s, I s → PartialOmega O s) : PartialModel O where
  State t := ↥(partialReachableBehaviors I h t)
  act := partialMinimalAct I h
  act_id := partialMinimalAct_id I h
  act_comp := partialMinimalAct_comp I h
  observe _ b := b.1.value _ b.1.id_mem

/-- Initial partial behaviors lie in the minimal carrier. -/
theorem partial_initial_mem (h : ∀ s, I s → PartialOmega O s) (s : C) (a : I s) :
    partialReachableBehaviors I h s (h s a) := by
  exact ⟨s,a,𝟙 s,(h s a).id_mem,residual_id _ _⟩

/-- Named initial states in the partial minimal realization. -/
def partialMinimalInitial (h : ∀ s, I s → PartialOmega O s) (s : C) (a : I s) :
    (partialMinimalModel I h).State s := ⟨h s a, partial_initial_mem I h s a⟩

/-- Partial evaluation exists and reflects domains for every realization. -/
theorem partial_reach_is_morphism (A : PartialModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → PartialOmega O s) (hi : PartialRealizes I A i h) :
    ∃ f : partialWordModel I h ⟶ A,
      (∀ s a, f.map s (partialWordInitial I h s a) = i s a) ∧
      (∀ t a, f.map t a ∈ A.act a.2.2.1 (i a.1 a.2.1)) := by
  have hd {s t : C} (a : I s) (w : s ⟶ t) : (h s a).domain w ↔ (A.act w (i s a)).Dom :=
    Iff.of_eq (congrArg (fun b : PartialOmega O s => b.domain w) (hi s a).symm)
  let ev (t : C) (z : PartialWord I h t) := (A.act z.2.2.1 (i z.1 z.2.1)).get
    ((hd z.2.1 z.2.2.1).mp z.2.2.2)
  have hm (t : C) (z : PartialWord I h t) : ev t z ∈ A.act z.2.2.1 (i z.1 z.2.1) := Part.get_mem _
  refine ⟨⟨ev, ?_, ?_⟩, ?_, hm⟩
  · intro s t f z
    rcases z with ⟨r,a,w,hw⟩
    have eqn := act_after_get A w f (i r a) ((hd a w).mp hw)
    apply Part.ext'
    · change (h r a).domain (w ≫ f) ↔ (A.act f _).Dom
      rw [hd, eqn]
    · intro k l
      exact Part.mem_unique (eqn ▸ hm t ⟨r,a,w ≫ f,k⟩) (Part.get_mem l)
  · intro t z
    exact same_value (hi _ _) z.2.2.1 _ _
  · intro s a
    have hm' := hm s (partialWordInitial I h s a)
    change _ ∈ A.act (𝟙 s) _ at hm'
    rw [A.act_id] at hm'
    exact Part.mem_some_iff.mp hm'

/-- For Proposition 9.26, membership in a path result requires an executable word from a named state
before taking the quotient. -/
def partialReachableStates (A : PartialModel O) (i : ∀ s, I s → A.State s) (t : C) : Set (A.State t) :=
  {x | ∃ (s : C) (a : I s) (w : s ⟶ t), x ∈ A.act w (i s a)}

/-- The behavior image of reachable partial states consists precisely of the enabled named residuals. -/
private theorem partial_image_eq (A : PartialModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → PartialOmega O s) (hi : PartialRealizes I A i h) (t : C) :
    Set.range (fun x : partialReachableStates I A i t => (partialBehavior A).map t x.1) =
      partialReachableBehaviors I h t := by
  have he (s : C) (a : I s) (w : s ⟶ t) :
      (A.act w (i s a)).map ((partialBehavior A).map t) = partialOmegaAct w (h s a) :=
    ((partialBehavior A).natural w _).trans (congrArg (partialOmegaAct w) (hi s a))
  ext b
  constructor
  · rintro ⟨⟨x,s,a,w,hx⟩,rfl⟩
    obtain ⟨hw,e⟩ := he s a w ▸ Part.mem_map ((partialBehavior A).map t) hx
    exact ⟨s,a,w,hw,e⟩
  · rintro ⟨s,a,w,hw,rfl⟩
    have hm : partialResidual (h s a) w hw ∈ partialOmegaAct w (h s a) := Part.get_mem hw
    rw [← he s a w] at hm
    obtain ⟨x,hx,e⟩ := (Part.mem_map_iff _).mp hm
    exact ⟨⟨x,s,a,w,hx⟩,e⟩

/-- Quotient of any partial reachable carrier by full behavior equality. -/
theorem partial_reachable_quotient_equiv (A : PartialModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → PartialOmega O s)
    (hi : PartialRealizes I A i h) (t : C) :
    Nonempty (Quotient (Setoid.ker (fun x : partialReachableStates I A i t =>
      (partialBehavior A).map t x.1)) ≃ (partialMinimalModel I h).State t) := by
  exact ⟨(Setoid.quotientKerEquivRange _).trans
    (Equiv.setCongr (partial_image_eq I A i h hi t))⟩

/-- Each state of the partial image in Proposition 9.26 carries the name and enabled path witnessing
its reachability. -/
theorem partialMinimalModel_reachable (h : ∀ s, I s → PartialOmega O s) :
    PartialReachable I (partialMinimalModel I h) (partialMinimalInitial I h) := by
  intro t b
  obtain ⟨s,a,w,hw,e⟩ := b.2
  exact ⟨s,a,w,hw,Subtype.ext e⟩

/-- The complete behavior of a minimal partial state agrees with its underlying domain and values. -/
private theorem partial_minimal_behavior_val (h : ∀ s, I s → PartialOmega O s) (s : C)
    (x : (partialMinimalModel I h).State s) : (partialBehavior (partialMinimalModel I h)).map s x = x.1 := by
  apply PartialOmega.ext
  · intro t f
    rfl
  · intro t f
    exact fun _ _ => path_value_congr x.1 (Category.comp_id f) _ _

/-- The minimal partial image realizes the prescribed complete behavior. -/
theorem partialMinimalModel_realizes (h : ∀ s, I s → PartialOmega O s) :
    PartialRealizes I (partialMinimalModel I h) (partialMinimalInitial I h) h := by
  intro s a
  exact partial_minimal_behavior_val I h s _

/-- Partial minimal image behavior separates all its states. -/
theorem partialMinimalModel_behavior_injective (h : ∀ s, I s → PartialOmega O s) (t : C) :
    Function.Injective ((partialBehavior (partialMinimalModel I h)).map t) := by
  intro x y e
  exact Subtype.ext (((partial_minimal_behavior_val I h t x).symm.trans e).trans
    (partial_minimal_behavior_val I h t y))

/-- Mapping partial values along an injection reflects equality of both their domains and values. -/
private theorem map_injective_of_injective {X Y : Type*} (f : X → Y) (hf : Function.Injective f) :
    Function.Injective (Part.map f) := by
  intro a b e
  have hd := congrArg Part.Dom e
  refine Part.ext' (o := a) (p := b) (Iff.of_eq hd) ?_
  intro ha hb
  have hv := Part.get_eq_get_of_eq (Part.map f a) ha e
  exact hf hv

/-- A sortwise bijective morphism of partial models has an inverse preserving observations and domains. -/
private def partialIso {A B : PartialModel O} (f : A ⟶ B) (hf : ∀ s, Function.Bijective (f.map s)) :
    A ≅ B := by
  let e (s : C) := Equiv.ofBijective (f.map s) (hf s)
  refine ⟨f, ⟨fun s => (e s).symm, ?_, ?_⟩, ?_, ?_⟩
  · intro s t w x
    apply map_injective_of_injective (f.map t) (hf t).1
    rw [Part.map_map, Part.map_id' (f := f.map t ∘ (e t).symm) (fun y => (e t).apply_symm_apply y),
      f.natural]
    exact congrArg (B.act w) ((e s).apply_symm_apply x).symm
  · intro s x
    exact (f.observation s _).symm.trans (congrArg (B.observe s) ((e s).apply_symm_apply x))
  · apply PartialHom.ext
    funext s x
    exact (e s).symm_apply_apply x
  · apply PartialHom.ext
    funext s x
    exact (e s).apply_symm_apply x

/-- Proposition 9.26: unique partial minimal isomorphism preserves initials,
operations, observations and definedness in both directions. -/
theorem partial_minimal_unique (A : PartialModel O) (i : ∀ s, I s → A.State s)
    (h : ∀ s, I s → PartialOmega O s) (hi : PartialRealizes I A i h)
    (hr : PartialReachable I A i)
    (hs : ∀ t, Function.Injective ((partialBehavior A).map t)) :
    ∃! e : A ≅ partialMinimalModel I h,
      ∀ s a, e.hom.map s (i s a) = partialMinimalInitial I h s a := by
  have himg (t : C) : Set.range ((partialBehavior A).map t) = partialReachableBehaviors I h t := by
    rw [← partial_image_eq I A i h hi t]
    ext b
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x, hr t x⟩, rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.1,rfl⟩
  let j (t : C) : A.State t → (partialMinimalModel I h).State t := fun x =>
    ⟨(partialBehavior A).map t x, himg t ▸ Set.mem_range_self x⟩
  let f : A ⟶ partialMinimalModel I h :=
    { map := j
      natural := by
        intro s t w x
        apply map_injective_of_injective (@Subtype.val _ _) Subtype.val_injective
        rw [Part.map_map]
        exact (partialBehavior A).natural w x
      observation := fun s x => (partialBehavior A).observation s x }
  have bij (s : C) : Function.Bijective (j s) := by
    refine ⟨fun x y e => hs s (congrArg Subtype.val e), ?_⟩
    intro b
    have hb : b.1 ∈ Set.range ((partialBehavior A).map s) := by rw [himg]; exact b.2
    obtain ⟨x,hx⟩ := hb
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨partialIso f bij, fun s a => Subtype.ext (hi s a), ?_⟩
  intro e _
  apply Iso.ext
  apply PartialHom.ext
  funext t x
  have eqn := partial_hom_eq_behavior A (e.hom ≫ partialBehavior (partialMinimalModel I h))
  have he := congrArg (fun m : A ⟶ partialOmegaModel => m.map t x) eqn
  exact Subtype.ext ((partial_minimal_behavior_val I h t _).symm.trans he)

end Reachability

section ModelQuotients

/-- Full-observation equality as the usual kernel setoid. -/
def totalBehaviorSetoid (A : TotalModel O) (s : C) : Setoid (A.State s) :=
  Setoid.ker ((behavior A).map s)

/-- Word action descends through the all-observation kernel. -/
theorem total_quotient_act_respects (A : TotalModel O) {s t : C} (f : s ⟶ t)
    (x y : A.State s) (h : (totalBehaviorSetoid A s).r x y) :
    (totalBehaviorSetoid A t).r (A.act f x) (A.act f y) := by
  exact (((behavior A).natural f x).trans (congrArg (residual f) h)).trans
    ((behavior A).natural f y).symm

/-- The identity word makes immediate observation descend. -/
theorem total_quotient_observe_respects (A : TotalModel O) (s : C)
    (x y : A.State s) (h : (totalBehaviorSetoid A s).r x y) :
    A.observe s x = A.observe s y := by
  exact ((behavior A).observation s x).symm.trans
    ((congrArg (fun b : Omega O s => b s (𝟙 s)) h).trans ((behavior A).observation s y))

/-- Actual quotient operation, rather than an assumed quotient certificate. -/
def totalQuotientAct (A : TotalModel O) {s t : C} (f : s ⟶ t) :
    Quotient (totalBehaviorSetoid A s) → Quotient (totalBehaviorSetoid A t) :=
  Quotient.map (A.act f) (total_quotient_act_respects A f)

/-- Agreement on the empty path lets the current observation descend to total behavior classes in
Proposition 9.26. -/
def totalQuotientObserve (A : TotalModel O) (s : C) :
    Quotient (totalBehaviorSetoid A s) → O s :=
  Quotient.lift (A.observe s) (total_quotient_observe_respects A s)

/-- For Proposition 9.26, applying the class map to the original identity Law verifies the unit on
total classes. -/
theorem totalQuotientAct_id (A : TotalModel O) (s : C)
    (x : Quotient (totalBehaviorSetoid A s)) : totalQuotientAct A (𝟙 s) x = x := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk _) (A.act_id s x)

/-- The total quotient of Proposition 9.26 inherits path composition by applying the class map to
the Law on representatives. -/
theorem totalQuotientAct_comp (A : TotalModel O) {s t r : C}
    (f : s ⟶ t) (g : t ⟶ r) (x : Quotient (totalBehaviorSetoid A s)) :
    totalQuotientAct A (f ≫ g) x = totalQuotientAct A g (totalQuotientAct A f x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk _) (A.act_comp f g x)

/-- The total observation quotient as a model in the same category. -/
def totalObservationQuotient (A : TotalModel O) : TotalModel O where
  State s := Quotient (totalBehaviorSetoid A s)
  act := totalQuotientAct A
  act_id := totalQuotientAct_id A
  act_comp := totalQuotientAct_comp A
  observe := totalQuotientObserve A

/-- Reachable total states are closed under every path. -/
theorem total_reachable_closed (I : C → Type u) (A : TotalModel O)
    (i : ∀ s, I s → A.State s) {s t : C} (f : s ⟶ t)
    (x : reachableStates I A i s) : reachableStates I A i t (A.act f x.1) := by
  obtain ⟨⟨r,a,w⟩,hx⟩ := x.2
  exact ⟨⟨r,a,w ≫ f⟩, (A.act_comp w f _).trans (congrArg (A.act f) hx)⟩

/-- The reachable submodel, before passing to the observation quotient. -/
def totalReachableModel (I : C → Type u) (A : TotalModel O)
    (i : ∀ s, I s → A.State s) : TotalModel O where
  State t := ↥(reachableStates I A i t)
  act f x := ⟨A.act f x.1, total_reachable_closed I A i f x⟩
  act_id s x := by apply Subtype.ext; exact A.act_id s x.1
  act_comp f g x := by apply Subtype.ext; exact A.act_comp f g x.1
  observe s x := A.observe s x.1

/-- Proposition 9.26 at model level, retaining operations and observations. -/
theorem total_reachable_quotient_iso (I : C → Type u) (A : TotalModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → Omega O s)
    (hi : TotalRealizes I A i h) :
    Nonempty (totalObservationQuotient (totalReachableModel I A i) ≅ minimalModel I h) := by
  let B := totalReachableModel I A i
  let D := totalObservationQuotient B
  let j (s : C) (a : I s) : B.State s := ⟨i s a, ⟨⟨s,a,𝟙 s⟩, A.act_id s _⟩⟩
  let k (s : C) (a : I s) : D.State s := Quotient.mk _ (j s a)
  have hq (s : C) (x : B.State s) :
      (behavior D).map s (Quotient.mk _ x) = (behavior B).map s x := rfl
  have hb (s : C) (x : B.State s) : (behavior B).map s x = (behavior A).map s x.1 := rfl
  have realizes : TotalRealizes I D k h := fun s a => (hq s _).trans ((hb s _).trans (hi s a))
  have reaches : TotalReachable I D k := by
    intro s z
    induction z using Quotient.inductionOn with
    | _ x =>
      obtain ⟨⟨t,a,w⟩,hx⟩ := x.2
      exact ⟨t,a,w,congrArg (Quotient.mk _) (Subtype.ext hx : B.act w (j t a) = x)⟩
  have sep (s : C) : Function.Injective ((behavior D).map s) := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound ((hq s x).symm.trans (e.trans (hq s y)))
  exact ⟨(total_minimal_unique I D k h realizes reaches sep).exists.choose⟩

/-- Proposition 9.26 computes the image of each reachable representative under
any quotient-to-image isomorphism by evaluating its original total behavior. -/
theorem total_reachable_quotient_iso_apply (I : C → Type u) (A : TotalModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → Omega O s)
    (e : totalObservationQuotient (totalReachableModel I A i) ≅ minimalModel I h)
    (s : C) (x : reachableStates I A i s) :
    (e.hom.map s (Quotient.mk _ x)).val = (behavior A).map s x.val := by
  let D := totalObservationQuotient (totalReachableModel I A i)
  have he := congrArg (fun m : D ⟶ omegaModel => m.map s (Quotient.mk _ x))
    (total_hom_eq_behavior D (e.hom ≫ behavior (minimalModel I h)))
  exact (minimal_behavior_val I h s _).symm.trans he

/-- The quotient comparison of Proposition 9.26 preserves the names of the initial states. -/
theorem total_reachable_quotient_iso_initial (I : C → Type u) (A : TotalModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → Omega O s)
    (hi : TotalRealizes I A i h)
    (e : totalObservationQuotient (totalReachableModel I A i) ≅ minimalModel I h)
    (s : C) (a : I s) :
    e.hom.map s (Quotient.mk _ ⟨i s a, ⟨⟨s, a, 𝟙 s⟩, A.act_id s _⟩⟩) =
      minimalInitial I h s a :=
  Subtype.ext ((total_reachable_quotient_iso_apply I A i h e s _).trans (hi s a))

/-- Partial full-observation equality as a kernel setoid. -/
def partialBehaviorSetoid (A : PartialModel O) (s : C) : Setoid (A.State s) :=
  Setoid.ker ((partialBehavior A).map s)

/-- Mapping each result to its behavior class gives a representative-independent
partial function, including representative-independent definedness. -/
theorem partial_quotient_act_respects (A : PartialModel O) {s t : C} (f : s ⟶ t)
    (x y : A.State s) (h : (partialBehaviorSetoid A s).r x y) :
    (A.act f x).map (Quotient.mk (partialBehaviorSetoid A t)) =
      (A.act f y).map (Quotient.mk (partialBehaviorSetoid A t)) := by
  have e : (A.act f x).map ((partialBehavior A).map t) = (A.act f y).map ((partialBehavior A).map t) :=
    (((partialBehavior A).natural f x).trans (congrArg (partialOmegaAct f) h)).trans
      ((partialBehavior A).natural f y).symm
  have hd := congrArg Part.Dom e
  refine Part.ext' ?_ ?_
  · exact Iff.of_eq hd
  intro hx hy
  have hv := Part.get_eq_get_of_eq ((A.act f x).map ((partialBehavior A).map t)) hx e
  exact Quotient.sound hv

/-- In Proposition 9.26 equal partial behaviors agree on executability and successor classes,
allowing the action to descend. -/
def partialQuotientAct (A : PartialModel O) {s t : C} (f : s ⟶ t) :
    Quotient (partialBehaviorSetoid A s) →. Quotient (partialBehaviorSetoid A t) :=
  Quotient.lift (fun x => (A.act f x).map (Quotient.mk (partialBehaviorSetoid A t)))
    (partial_quotient_act_respects A f)

/-- Immediate partial observation is constant on behavior classes. -/
theorem partial_quotient_observe_respects (A : PartialModel O) (s : C)
    (x y : A.State s) (h : (partialBehaviorSetoid A s).r x y) :
    A.observe s x = A.observe s y := by
  exact ((partialBehavior A).observation s x).symm.trans
    ((congrArg (fun b : PartialOmega O s => b.value (𝟙 s) b.id_mem) h).trans
      ((partialBehavior A).observation s y))

/-- The empty path belongs to every partial domain, so its value defines the observation on each
class in Proposition 9.26. -/
def partialQuotientObserve (A : PartialModel O) (s : C) :
    Quotient (partialBehaviorSetoid A s) → O s :=
  Quotient.lift (A.observe s) (partial_quotient_observe_respects A s)

/-- The original unit returns a defined result on every representative, giving the partial quotient
unit in Proposition 9.26. -/
theorem partialQuotientAct_id (A : PartialModel O) (s : C) :
    partialQuotientAct A (𝟙 s) = PFun.id _ := by
  funext z
  induction z using Quotient.inductionOn with
  | _ x =>
    change (A.act (𝟙 s) x).map _ = Part.some _
    rw [A.act_id, PFun.id_apply, Part.map_some]

/-- Composition Law of the partial quotient includes domains. -/
theorem partialQuotientAct_comp (A : PartialModel O) {s t r : C}
    (f : s ⟶ t) (g : t ⟶ r) :
    partialQuotientAct A (f ≫ g) = (partialQuotientAct A g).comp (partialQuotientAct A f) := by
  funext z
  induction z using Quotient.inductionOn with
  | _ x =>
    change (A.act (f ≫ g) x).map _ = ((A.act f x).map _).bind _
    rw [A.act_comp, PFun.comp_apply, Part.map_bind, Part.bind_map]
    rfl

/-- The partial observation quotient in the domain-reflecting model category. -/
def partialObservationQuotient (A : PartialModel O) : PartialModel O where
  State s := Quotient (partialBehaviorSetoid A s)
  act := partialQuotientAct A
  act_id := partialQuotientAct_id A
  act_comp := partialQuotientAct_comp A
  observe := partialQuotientObserve A

/-- Any enabled operation on a reachable partial state has reachable value. -/
theorem partial_reachable_state_closed (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) {s t : C} (f : s ⟶ t)
    (x : partialReachableStates I A i s) (hx : (A.act f x.1).Dom) :
    partialReachableStates I A i t ((A.act f x.1).get hx) := by
  obtain ⟨r,a,w,hw⟩ := x.2
  refine ⟨r,a,w ≫ f,?_⟩
  rw [A.act_comp, PFun.comp_apply]
  exact Part.mem_bind hw (Part.get_mem hx)

/-- Restriction of an actual partial operation to the reachable carriers. -/
def partialReachableAct (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) {s t : C} (f : s ⟶ t) :
    partialReachableStates I A i s →. partialReachableStates I A i t := fun x =>
  ⟨(A.act f x.1).Dom, fun hx =>
    ⟨(A.act f x.1).get hx, partial_reachable_state_closed I A i f x hx⟩⟩

/-- For Proposition 9.26, injectivity of the reachable subtype inclusion transfers the ambient
partial identity Law. -/
theorem partialReachableAct_id (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) (s : C) : partialReachableAct I A i (𝟙 s) = PFun.id _ := by
  funext x
  apply map_injective_of_injective Subtype.val Subtype.val_injective
  change (A.act (𝟙 s) x.1) = Part.some x.1
  rw [A.act_id, PFun.id_apply]

/-- The reachable inclusion reflects equality of partial results, transferring composition with its
domains in Proposition 9.26. -/
theorem partialReachableAct_comp (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) {s t r : C} (f : s ⟶ t) (g : t ⟶ r) :
    partialReachableAct I A i (f ≫ g) =
      (partialReachableAct I A i g).comp (partialReachableAct I A i f) := by
  funext x
  apply map_injective_of_injective Subtype.val Subtype.val_injective
  change A.act (f ≫ g) x.1 = _
  rw [A.act_comp]
  rfl

/-- Proposition 9.26 restricts observations and enabled actions to states reached from the given
names before forming behavior classes. -/
def partialReachableModel (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) : PartialModel O where
  State t := ↥(partialReachableStates I A i t)
  act := partialReachableAct I A i
  act_id := partialReachableAct_id I A i
  act_comp := partialReachableAct_comp I A i
  observe s x := A.observe s x.1

/-- Proposition 9.26 for partial models at model level. -/
theorem partial_reachable_quotient_iso (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → PartialOmega O s)
    (hi : PartialRealizes I A i h) :
    Nonempty (partialObservationQuotient (partialReachableModel I A i) ≅ partialMinimalModel I h) := by
  let B := partialReachableModel I A i
  let D := partialObservationQuotient B
  let j (s : C) (a : I s) : B.State s :=
    ⟨i s a, ⟨s,a,𝟙 s,by rw [A.act_id]; exact Part.mem_some _⟩⟩
  let k (s : C) (a : I s) : D.State s := Quotient.mk _ (j s a)
  let inc : B ⟶ A := ⟨fun _ x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩
  let proj : B ⟶ D := ⟨fun _ => Quotient.mk _, fun _ _ => rfl, fun _ _ => rfl⟩
  have hq (s : C) (x : B.State s) :
      (partialBehavior D).map s (Quotient.mk _ x) = (partialBehavior B).map s x :=
    congrArg (fun m : B ⟶ partialOmegaModel => m.map s x)
      (partial_hom_eq_behavior B (proj ≫ partialBehavior D))
  have hb (s : C) (x : B.State s) : (partialBehavior B).map s x = (partialBehavior A).map s x.1 :=
    congrArg (fun m : B ⟶ partialOmegaModel => m.map s x)
      (partial_hom_eq_behavior B (inc ≫ partialBehavior A)).symm
  have realizes : PartialRealizes I D k h := fun s a => (hq s _).trans ((hb s _).trans (hi s a))
  have reaches : PartialReachable I D k := by
    intro s z
    induction z using Quotient.inductionOn with
    | _ x =>
      obtain ⟨t,a,w,hw⟩ := x.2
      obtain ⟨hd,hv⟩ := hw
      have hx : x ∈ B.act w (j t a) := ⟨hd,Subtype.ext hv⟩
      exact ⟨t,a,w,Part.mem_map (Quotient.mk _) hx⟩
  have sep (s : C) : Function.Injective ((partialBehavior D).map s) := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound ((hq s x).symm.trans (e.trans (hq s y)))
  exact ⟨(partial_minimal_unique I D k h realizes reaches sep).exists.choose⟩

/-- The image of a reachable representative under any partial quotient-to-image
isomorphism is its original behavior, including all definedness data. -/
theorem partial_reachable_quotient_iso_apply (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → PartialOmega O s)
    (e : partialObservationQuotient (partialReachableModel I A i) ≅ partialMinimalModel I h)
    (s : C) (x : partialReachableStates I A i s) :
    (e.hom.map s (Quotient.mk _ x)).val = (partialBehavior A).map s x.val := by
  let B := partialReachableModel I A i
  let D := partialObservationQuotient B
  let inc : B ⟶ A := ⟨fun _ y => y.val, fun _ _ => rfl, fun _ _ => rfl⟩
  let proj : B ⟶ D := ⟨fun _ => Quotient.mk _, fun _ _ => rfl, fun _ _ => rfl⟩
  have he := congrArg (fun m : D ⟶ partialOmegaModel => m.map s (Quotient.mk _ x))
    (partial_hom_eq_behavior D (e.hom ≫ partialBehavior (partialMinimalModel I h)))
  have hq := congrArg (fun m : B ⟶ partialOmegaModel => m.map s x)
    (partial_hom_eq_behavior B (proj ≫ partialBehavior D))
  have hb := congrArg (fun m : B ⟶ partialOmegaModel => m.map s x)
    (partial_hom_eq_behavior B (inc ≫ partialBehavior A))
  exact (partial_minimal_behavior_val I h s _).symm.trans (he.trans (hq.trans hb.symm))

/-- The partial quotient comparison preserves each named initial behavior of Proposition 9.26. -/
theorem partial_reachable_quotient_iso_initial (I : C → Type u) (A : PartialModel O)
    (i : ∀ s, I s → A.State s) (h : ∀ s, I s → PartialOmega O s)
    (hi : PartialRealizes I A i h)
    (e : partialObservationQuotient (partialReachableModel I A i) ≅ partialMinimalModel I h)
    (s : C) (a : I s) :
    e.hom.map s (Quotient.mk _ ⟨i s a, ⟨s, a, 𝟙 s, by rw [A.act_id]; exact Part.mem_some _⟩⟩) =
      partialMinimalInitial I h s a :=
  Subtype.ext ((partial_reachable_quotient_iso_apply I A i h e s _).trans (hi s a))

end ModelQuotients

section Linear

variable {R : Type u} [CommRing R]
variable (E J Q : C → Type u)
variable [∀ s, AddCommGroup (E s)] [∀ s, Module R (E s)]
variable [∀ s, AddCommGroup (J s)] [∀ s, Module R (J s)]
variable [∀ s, AddCommGroup (Q s)] [∀ s, Module R (Q s)]

/-- §9.8: a linear action of the actual path category, with its path Laws.
Input and output modules are arbitrary here; finite free ports are a
specialization, without restricting the state modules. -/
structure LinearRealization where
  act : ∀ {s t}, (s ⟶ t) → E s →ₗ[R] E t
  act_id : ∀ s, act (𝟙 s) = LinearMap.id
  act_comp : ∀ {s t r} (f : s ⟶ t) (g : t ⟶ r), act (f ≫ g) = (act g).comp (act f)
  input : ∀ s, J s →ₗ[R] E s
  observe : ∀ s, E s →ₗ[R] Q s

variable {E J Q}

/-- Forgetting linearity connects this realization to Construction 9.25. -/
def LinearRealization.toTotalModel (A : LinearRealization (R := R) E J Q) : TotalModel Q where
  State := E
  act f := A.act f
  act_id s x := by rw [A.act_id]; rfl
  act_comp f g x := by rw [A.act_comp]; rfl
  observe := fun s => A.observe s

/-- The reachable submodule generated by all inputs propagated along paths. -/
def reachableSubmodule (A : LinearRealization (R := R) E J Q) (s : C) : Submodule R (E s) :=
  ⨆ (t : C) (w : t ⟶ s), LinearMap.range ((A.act w).comp (A.input t))

/-- All-word linear behavior in the product of output modules. -/
def linearBehavior (A : LinearRealization (R := R) E J Q) (s : C) :
    E s →ₗ[R] (∀ w : Σ t, s ⟶ t, Q w.1) :=
  LinearMap.pi (fun w => (A.observe w.1).comp (A.act w.2))

/-- Linear and set-valued behavior agree at every actual path. -/
theorem linearBehavior_apply (A : LinearRealization (R := R) E J Q) {s t : C}
    (w : s ⟶ t) (x : E s) :
    linearBehavior A s x ⟨t, w⟩ =
      (behavior A.toTotalModel).map s x t w := rfl

/-- Each path applied to an input lands in the corresponding summand of the reachable submodule. -/
private theorem path_input_mem (A : LinearRealization (R := R) E J Q) {s t : C} (w : s ⟶ t) (a : J s) :
    A.act w (A.input s a) ∈ reachableSubmodule A t :=
  (le_iSup_of_le s (le_iSup_of_le w le_rfl) :
    LinearMap.range ((A.act w).comp (A.input s)) ≤ reachableSubmodule A t) ⟨a,rfl⟩

/-- Operations preserve the generated reachable submodules. -/
theorem linear_reachable_invariant (A : LinearRealization (R := R) E J Q)
    {s t : C} (w : s ⟶ t) :
    reachableSubmodule A s ≤ (reachableSubmodule A t).comap (A.act w) := by
  apply iSup_le
  intro r
  apply iSup_le
  intro f
  rintro _ ⟨a,rfl⟩
  change A.act w (A.act f (A.input r a)) ∈ reachableSubmodule A t
  rw [← LinearMap.comp_apply, ← A.act_comp]
  exact path_input_mem A (f ≫ w) a

/-- Operations preserve the all-word observation kernels. -/
theorem linear_kernel_invariant (A : LinearRealization (R := R) E J Q)
    {s t : C} (w : s ⟶ t) :
    LinearMap.ker (linearBehavior A s) ≤ (LinearMap.ker (linearBehavior A t)).comap (A.act w) := by
  intro x hx
  change linearBehavior A s x = 0 at hx
  change linearBehavior A t (A.act w x) = 0
  funext ⟨r,f⟩
  have eqn := congrFun hx ⟨r,w ≫ f⟩
  change A.observe r (A.act (w ≫ f) x) = 0 at eqn
  rw [A.act_comp] at eqn
  exact eqn

/-- Restricting linear behavior to the span of propagated inputs in §9.8 gives the map whose kernel
defines the observation quotient. -/
def restrictedLinearBehavior (A : LinearRealization (R := R) E J Q) (s : C) :=
  (linearBehavior A s).domRestrict (reachableSubmodule A s)

/-- The denominator is exactly the reachable part of the global kernel. -/
theorem restrictedLinearBehavior_ker (A : LinearRealization (R := R) E J Q) (s : C) :
    LinearMap.ker (restrictedLinearBehavior A s) =
      (LinearMap.ker (linearBehavior A s)).comap (reachableSubmodule A s).subtype := by
  rfl

/-- The observation quotient is the quotient of `V_s` by `V_s ∩ ker B_s`,
with the intersection represented inside `V_s` by comap along its inclusion. -/
abbrev LinearObservationQuotient (A : LinearRealization (R := R) E J Q) (s : C) :=
  reachableSubmodule A s ⧸ LinearMap.ker (restrictedLinearBehavior A s)

/-- §9.8: the required isomorphism is mathlib's first isomorphism theorem. -/
def linearObservationQuotientEquivRange (A : LinearRealization (R := R) E J Q) (s : C) :
    LinearObservationQuotient A s ≃ₗ[R] LinearMap.range (restrictedLinearBehavior A s) :=
  (restrictedLinearBehavior A s).quotKerEquivRange

/-- Restriction of each operation to the reachable modules. -/
def reachableLinearAct (A : LinearRealization (R := R) E J Q) {s t : C} (w : s ⟶ t) :
    reachableSubmodule A s →ₗ[R] reachableSubmodule A t where
  toFun x := ⟨A.act w x.1, linear_reachable_invariant A w x.2⟩
  map_add' x y := by apply Subtype.ext; exact (A.act w).map_add x.1 y.1
  map_smul' a x := by apply Subtype.ext; exact (A.act w).map_smul a x.1

/-- Restricted operations carry restricted behavior kernels into one another. -/
theorem restricted_kernel_invariant (A : LinearRealization (R := R) E J Q)
    {s t : C} (w : s ⟶ t) :
    LinearMap.ker (restrictedLinearBehavior A s) ≤
      (LinearMap.ker (restrictedLinearBehavior A t)).comap (reachableLinearAct A w) := by
  intro x hx
  exact linear_kernel_invariant A w hx

/-- The actual induced quotient operation uses mathlib `Submodule.mapQ`. -/
def quotientLinearAct (A : LinearRealization (R := R) E J Q) {s t : C} (w : s ⟶ t) :
    LinearObservationQuotient A s →ₗ[R] LinearObservationQuotient A t :=
  (LinearMap.ker (restrictedLinearBehavior A s)).mapQ
    (LinearMap.ker (restrictedLinearBehavior A t)) (reachableLinearAct A w)
    (restricted_kernel_invariant A w)

/-- Inputs land in the reachable module by the empty path. -/
theorem linear_input_mem (A : LinearRealization (R := R) E J Q) (s : C) (x : J s) :
    A.input s x ∈ reachableSubmodule A s := by
  have hx := path_input_mem A (𝟙 s) x
  rwa [A.act_id, LinearMap.id_apply] at hx

/-- The identity path puts every input in the reachable submodule, so the linear quotient of §9.8
inherits an input map. -/
def reachableLinearInput (A : LinearRealization (R := R) E J Q) (s : C) :
    J s →ₗ[R] reachableSubmodule A s where
  toFun x := ⟨A.input s x, linear_input_mem A s x⟩
  map_add' x y := by apply Subtype.ext; exact (A.input s).map_add x y
  map_smul' a x := by apply Subtype.ext; exact (A.input s).map_smul a x

/-- Empty-path observation vanishes on the full behavior kernel. -/
theorem restricted_kernel_le_observe (A : LinearRealization (R := R) E J Q) (s : C) :
    LinearMap.ker (restrictedLinearBehavior A s) ≤
      LinearMap.ker ((A.observe s).domRestrict (reachableSubmodule A s)) := by
  intro x hx
  change linearBehavior A s x.1 = 0 at hx
  have e := congrFun hx ⟨s,𝟙 s⟩
  change A.observe s (A.act (𝟙 s) x.1) = 0 at e
  rw [A.act_id, LinearMap.id_apply] at e
  exact e

/-- The induced input on the linear observation quotient. -/
def quotientLinearInput (A : LinearRealization (R := R) E J Q) (s : C) :
    J s →ₗ[R] LinearObservationQuotient A s :=
  (LinearMap.ker (restrictedLinearBehavior A s)).mkQ.comp (reachableLinearInput A s)

/-- The induced observation on the linear observation quotient. -/
def quotientLinearObserve (A : LinearRealization (R := R) E J Q) (s : C) :
    LinearObservationQuotient A s →ₗ[R] Q s :=
  (LinearMap.ker (restrictedLinearBehavior A s)).liftQ
    ((A.observe s).domRestrict (reachableSubmodule A s)) (restricted_kernel_le_observe A s)

/-- Identity and composition Laws are inherited on quotient carriers. -/
theorem quotientLinearAct_laws (A : LinearRealization (R := R) E J Q) :
    (∀ s, quotientLinearAct A (𝟙 s) = LinearMap.id) ∧
    (∀ (s t r : C) (f : s ⟶ t) (g : t ⟶ r),
      quotientLinearAct A (f ≫ g) = (quotientLinearAct A g).comp (quotientLinearAct A f)) := by
  constructor
  · intro s
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      apply congrArg (Submodule.Quotient.mk (p := LinearMap.ker (restrictedLinearBehavior A s)))
      apply Subtype.ext
      change A.act (𝟙 s) y.1 = y.1
      rw [A.act_id, LinearMap.id_apply]
  · intro s t r f g
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      apply congrArg (Submodule.Quotient.mk (p := LinearMap.ker (restrictedLinearBehavior A r)))
      apply Subtype.ext
      exact LinearMap.congr_fun (A.act_comp f g) y.1

/-- The actual quotient remains a linear realization with the same ports. -/
def quotientLinearRealization (A : LinearRealization (R := R) E J Q) :
    LinearRealization (R := R) (LinearObservationQuotient A) J Q where
  act := quotientLinearAct A
  act_id := (quotientLinearAct_laws A).1
  act_comp f g := (quotientLinearAct_laws A).2 _ _ _ f g
  input := quotientLinearInput A
  observe := quotientLinearObserve A

/-- Every additional linear Law holding on the original operations descends.
This includes arbitrary finite linear combinations of parallel path maps. -/
theorem quotientLinearAct_linear_law (A : LinearRealization (R := R) E J Q)
    {s t : C} (K : Type u) (c : K → R) (w : K → (s ⟶ t)) (F : Finset K)
    (h : ∑ k ∈ F, c k • A.act (w k) = 0) :
    ∑ k ∈ F, c k • quotientLinearAct A (w k) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    have hr : ∑ k ∈ F, c k • reachableLinearAct A (w k) y = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, reachableLinearAct] using
          LinearMap.congr_fun h y.1
    have eqn := congrArg (LinearMap.ker (restrictedLinearBehavior A t)).mkQ hr
    simpa only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, quotientLinearAct, Submodule.mapQ_apply, Submodule.mkQ_apply] using eqn

/-- Connecting the action directly to Part 2's existing named-operation system. -/
def LinearRealization.toPart2 (A : LinearRealization (R := R) E J Q) :
    SHIGURE.MinimalRing.LinearSystem (R := R) (fun s t => s ⟶ t) E J where
  input := A.input
  operation := A.act

/-- Interpret Part 2 typed words as actual arrows modulo the path Laws. -/
def pathOfWord {s t : C} (w : SHIGURE.Minimal.Word (fun s t : C => s ⟶ t) s t) : s ⟶ t := by
  induction w with
  | nil => exact 𝟙 _
  | snoc w e ih => exact ih ≫ e

/-- Existing Part 2 word evaluation is the action of its category arrow. -/
theorem evaluate_part2_eq (A : LinearRealization (R := R) E J Q) {s t : C}
    (w : SHIGURE.Minimal.Word (fun s t : C => s ⟶ t) s t) :
    SHIGURE.MinimalRing.evaluate A.toPart2 w = A.act (pathOfWord w) := by
  induction w with
  | nil => exact (A.act_id _).symm
  | snoc w e ih =>
    rw [SHIGURE.MinimalRing.evaluate_snoc, ih]
    exact (A.act_comp (pathOfWord w) e).symm

/-- Word observations use precisely the Part 2 linear-system evaluation,
so input/observation composites agree before and after passing to category paths. -/
theorem part2_input_observation_eq (A : LinearRealization (R := R) E J Q)
    {s t : C} (w : SHIGURE.Minimal.Word (fun s t : C => s ⟶ t) s t) :
    (A.observe t).comp ((SHIGURE.MinimalRing.evaluate A.toPart2 w).comp (A.input s)) =
      (A.observe t).comp ((A.act (pathOfWord w)).comp (A.input s)) := by
  rw [evaluate_part2_eq]

/-- The induced linear quotient has exactly the same input-word observations.
The statement quantifies every actual arrow, including the identity. -/
theorem quotient_linear_input_observation_eq (A : LinearRealization (R := R) E J Q)
    {s t : C} (w : s ⟶ t) :
    (quotientLinearObserve A t).comp ((quotientLinearAct A w).comp (quotientLinearInput A s)) =
      (A.observe t).comp ((A.act w).comp (A.input s)) := by
  rfl

/-- Part 2's all-word reachability map has exactly the category reachability range. -/
theorem part2_reach_range_eq (A : LinearRealization (R := R) E J Q) (s : C) :
    LinearMap.range (SHIGURE.MinimalRing.allWordReachMap A.toPart2 s) = reachableSubmodule A s := by
  classical
  let G : Set (E s) := {x | ∃ (t : C) (w : t ⟶ s) (a : J t), x = A.act w (A.input t a)}
  have hr : LinearMap.range (SHIGURE.MinimalRing.allWordReachMap A.toPart2 s) = Submodule.span R G := by
    apply SHIGURE.Minimal.range_toModule_eq_span
    intro x
    constructor
    · rintro ⟨t,w,a,rfl⟩
      refine ⟨⟨t, .snoc (.nil t) w⟩, a, ?_⟩
      change _ = (SHIGURE.MinimalRing.evaluate A.toPart2 (.snoc (.nil t) w)) (A.input t a)
      rw [SHIGURE.MinimalRing.evaluate_snoc, SHIGURE.MinimalRing.evaluate_nil]
      rfl
    · rintro ⟨⟨t,w⟩,a,rfl⟩
      refine ⟨t,pathOfWord w,a,?_⟩
      change (SHIGURE.MinimalRing.evaluate A.toPart2 w) (A.input t a) = _
      rw [evaluate_part2_eq]
  rw [hr]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,w,a,rfl⟩
    exact path_input_mem A w a
  · apply iSup_le
    intro t
    apply iSup_le
    intro w
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨t,w,a,rfl⟩

end Linear

section FreePorts

variable {R : Type u} [CommRing R] (p q : C → Type u)
variable (E : C → Type u) [∀ s, AddCommGroup (E s)] [∀ s, Module R (E s)]

/-- §9.8's named standard-basis initial states for free input ports.
Finiteness is precisely the stated finite-free port specialization. -/
def basisInitial [∀ s, Fintype (p s)]
    (A : LinearRealization (R := R) E (fun s => p s → R) (fun s => q s → R))
    (s : C) (a : p s) : E s := by
  classical
  exact A.input s (Pi.single a 1)

/-- Initial behavior names are generated by the actual basis inputs. -/
def basisBehavior [∀ s, Fintype (p s)]
    (A : LinearRealization (R := R) E (fun s => p s → R) (fun s => q s → R))
    (s : C) (a : p s) : Omega (fun s => q s → R) s :=
  (behavior A.toTotalModel).map s (basisInitial p q E A s a)

/-- Curry/uncurry identifies the sigma-indexed linear product with total behavior. -/
def behaviorProductEquiv (s : C) :
    (∀ w : Σ t, s ⟶ t, q w.1 → R) ≃ₗ[R] Omega (fun t => q t → R) s where
  toFun f t w := f ⟨t, w⟩
  invFun f w := f w.1 w.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- §9.8: the observed reachable module equals the span of the set-model image
`M_h`, interpreted in the same product module. -/
theorem linear_behavior_range_eq_span [∀ s, Fintype (p s)]
    (A : LinearRealization (R := R) E (fun s => p s → R) (fun s => q s → R)) (s : C) :
    LinearMap.range ((behaviorProductEquiv (R := R) q s).toLinearMap.comp
      (restrictedLinearBehavior A s)) =
    Submodule.span R (reachableBehaviors p (basisBehavior p q E A) s) := by
  classical
  let L := (behaviorProductEquiv (R := R) q s).toLinearMap.comp (linearBehavior A s)
  let M := Submodule.span R (reachableBehaviors p (basisBehavior p q E A) s)
  have hb {t : C} (w : t ⟶ s) (a : p t) :
      L (A.act w (basisInitial p q E A t a)) = residual w (basisBehavior p q E A t a) :=
    (behavior A.toTotalModel).natural w _
  have hreach : reachableSubmodule A s ≤ M.comap L := by
    apply iSup_le
    intro t
    apply iSup_le
    intro w
    rintro _ ⟨v,rfl⟩
    change L (A.act w (A.input t v)) ∈ M
    have hv : v = ∑ a, v a • (Pi.single a 1 : p t → R) := by
      funext b
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [show L (A.act w (A.input t v)) =
        L (A.act w (A.input t (∑ a, v a • (Pi.single a 1 : p t → R)))) from
      congrArg (fun z => L (A.act w (A.input t z))) hv]
    simp only [map_sum, map_smul]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    change L (A.act w (basisInitial p q E A t a)) ∈ M
    rw [hb]
    exact Submodule.subset_span ⟨t,a,w,rfl⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact hreach x.2
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,a,w,rfl⟩
    exact ⟨⟨_,path_input_mem A w (Pi.single a 1)⟩, hb w a⟩

/-- The full §9.8 displayed isomorphism, with `M_h` in its native product. -/
theorem linear_observation_quotient_equiv_span [∀ s, Fintype (p s)]
    (A : LinearRealization (R := R) E (fun s => p s → R) (fun s => q s → R)) (s : C) :
    Nonempty (LinearObservationQuotient A s ≃ₗ[R]
      Submodule.span R (reachableBehaviors p (basisBehavior p q E A) s)) := by
  let e := behaviorProductEquiv (R := R) q s
  let B := restrictedLinearBehavior A s
  have H := linear_behavior_range_eq_span p q E A s
  rw [LinearMap.range_comp] at H
  exact ⟨((linearObservationQuotientEquivRange A s).trans (e.submoduleMap (LinearMap.range B))).trans
    (LinearEquiv.ofEq _ _ H)⟩

end FreePorts

end SHIGURE.FinalBehavior
