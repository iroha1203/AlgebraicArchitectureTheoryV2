import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathTables

/-! # Computing the groupoid operations on retained comparison tables (Theorem E.6)

## Implementation notes

Each operation uses only the original state and rule groupoids, without a search
for a representative. The input tables may repeat a semantic comparison. Equality
of decoded comparisons is detected on the realized state maps and the original
witnessed rule comparisons. This distinguishes all genuine automorphisms.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.Observation SHIGURE.FiniteDetermination.Search

universe c ch w wh e eh j

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} {S T : E ⥤ W} {n : ℕ} {pos : J → Fin (n + 1)} {fixed : J → W}
    {C : Type c} [Category.{ch} C] (x y z : PathTable S T n pos fixed)

/-- Primitive identity comparison, including the identity on every step witness. -/
def identities : Parts x x :=
  (fun i => 𝟙 (x.vertex i), fun i => 𝟙 (x.step i))

/-- Primitive composition at the original times without adding or removing steps. -/
def compose (a : Parts x y) (b : Parts y z) : Parts x z :=
  (fun i => a.1 i ≫ b.1 i, fun i => a.2 i ≫ b.2 i)

/-- Reverse each invertible comparison. The path itself still runs in its original direction. -/
def reverse (a : Parts x y) : Parts y x :=
  (fun i => Groupoid.inv (a.1 i), fun i => Groupoid.inv (a.2 i))

variable (pins : Enumeration J)
    (same : ∀ {u v : W}, (u ⟶ v) → (u ⟶ v) → Bool)

/-- Compare realized states at every vertex and rule comparisons at every step. -/
def sameParts (equal : ∀ {u v : E}, (u ⟶ v) → (u ⟶ v) → Bool)
    (a b : Parts x y) : Bool :=
  (times (n + 1)).values.all (fun i => same (a.1 i) (b.1 i)) &&
    (times n).values.all (fun i => equal (a.2 i) (b.2 i))

namespace Reading

variable (R : Reading S T C)
    (ok : ∀ {u v : W} (f g : u ⟶ v), same f g = true ↔ R.states.map f = R.states.map g)
    (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (steps : ∀ u v : E, Enumeration (u ⟶ v))

include ok

/-- Theorem E.6, separation. Testing all the original components decides equality in
the actual Hom type, including when distinct table names denote the same state action. -/
theorem sameParts_iff (equal : ∀ {u v : E}, (u ⟶ v) → (u ⟶ v) → Bool)
    (heq : ∀ {u v : E} (f g : u ⟶ v), equal f g = true ↔ f = g)
    (a b : Parts x y) (ha : a ∈ comparisons x y pins same arrows steps)
    (hb : b ∈ comparisons x y pins same arrows steps) :
    sameParts x y same equal a b = true ↔
      R.comparison x y pins same ok arrows steps a ha =
        R.comparison x y pins same ok arrows steps b hb := by
  simp only [sameParts, Bool.and_eq_true, all_iff, ok, heq]
  constructor
  · rintro ⟨hv, hs⟩
    exact hom_ext hv hs
  · intro h
    exact ⟨fun i => congrArg (fun f => f.fst.vertex i) h,
      fun i => congrArg (fun f => f.fst.edge i) h⟩

/-- A proposed table with the components of an actual arrow passes and reconstructs
that arrow exactly. -/
theorem retained (a : Parts x y) (f : R.path x ⟶ R.path y)
    (h : R.candidate x y a = readHom f) :
    ∃ ha : a ∈ comparisons x y pins same arrows steps,
      R.comparison x y pins same ok arrows steps a ha = f := by
  have ha : a ∈ comparisons x y pins same arrows steps := by
    rw [mem_comparisons_iff, R.check_iff_compatible x y pins same ok, h]
    exact readHom_compatible f
  refine ⟨ha, ?_⟩
  apply (homEquiv (R.path x) (R.path y)).symm.injective
  exact Subtype.ext h

/-- The computed component identity is present and is the actual identity of the path. -/
theorem identities_retained :
    ∃ h : identities x ∈ comparisons x x pins same arrows steps,
      R.comparison x x pins same ok arrows steps (identities x) h = 𝟙 (R.path x) := by
  apply R.retained
  rw [readHom_id]
  exact Prod.ext (funext fun i => R.states.map_id (x.vertex i)) rfl

/-- Closing under the computed componentwise composite realizes categorical composition. -/
theorem compose_retained (a : Parts x y) (b : Parts y z)
    (ha : a ∈ comparisons x y pins same arrows steps)
    (hb : b ∈ comparisons y z pins same arrows steps) :
    ∃ h : compose x y z a b ∈ comparisons x z pins same arrows steps,
      R.comparison x z pins same ok arrows steps (compose x y z a b) h =
        R.comparison x y pins same ok arrows steps a ha ≫
          R.comparison y z pins same ok arrows steps b hb := by
  apply R.retained
  rw [readHom_comp]
  exact Prod.ext (funext fun i => R.states.map_comp (a.1 i) (b.1 i)) rfl

/-- The inverse table passes all the same tests and realizes the actual inverse. -/
theorem reverse_retained (a : Parts x y) (ha : a ∈ comparisons x y pins same arrows steps) :
    ∃ h : reverse x y a ∈ comparisons y x pins same arrows steps,
      R.comparison y x pins same ok arrows steps (reverse x y a) h =
        Groupoid.inv (R.comparison x y pins same ok arrows steps a ha) := by
  apply R.retained
  rw [readHom_inv]
  refine Prod.ext (funext fun i => ?_) rfl
  change R.states.map (Groupoid.inv (a.1 i)) = Groupoid.inv (R.states.map (a.1 i))
  simp only [Groupoid.inv_eq_inv, Functor.map_inv]

end Reading

end SHIGURE.TimedPaths
