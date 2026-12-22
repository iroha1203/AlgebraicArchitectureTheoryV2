import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryComparison

/-! # A noninvertible comparison in both geometry categories (Example 22.2b)

## Implementation notes

All three directed components can identify distinct points simultaneously.
The raw and realization components are the specified identities in their
respective conventions. The coefficient projection is an actual ring
homomorphism. Its kernel does not obstruct any of the raw squares.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory

/-- Collapse the source and the tag of each object, keeping every configuration. -/
def collapse : BaseMap Bool Bool Step Bool Bool Step :=
  ⟨fun _ => false, Equiv.refl _, ⟨fun x => (x.1, false), fun f => ⟨f.down⟩⟩⟩

/-- The directed comparison satisfies every base and operation test. -/
theorem collapse_valid : collapse.Preserves base operations base operations where
  point := rfl
  normalize _ := rfl
  extract _ _ := id
  related X x y h := by
    change operations.related (X.map (Function.Embedding.refl _)) x y
    rw [Finset.map_refl]
    exact h
  identified X x y h := by
    change operations.identified (X.map (Function.Embedding.refl _)) x y
    rw [Finset.map_refl]
    exact h
  config _ := rfl
  form _ := rfl
  operations := ⟨fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  act _ _ := rfl

/-- A constant map to the other point would violate pointedness. -/
theorem wrong_source :
    ¬ BaseMap.Preserves { collapse with source := fun _ => true }
      base operations base operations :=
  fun h => Bool.false_ne_true h.point.symm

/-- Another total graph can fail the detector test. -/
theorem wrong_detector :
    ¬ LawMap.Preserves { LawMap.identity laws with detector := fun _ _ => false }
      id equations quantities equations quantities :=
  fun h => Bool.false_ne_true (h.detector ())

/-- Typed maps of the two parallel arrows can fail the functor law. -/
theorem wrong_arrow :
    ¬ OnArrows.Preserves (E := (names ℤ).Arrow) (F := (names ℤ).Arrow)
      ⟨id, fun _ => false⟩ arrows arrows :=
  fun h => Bool.false_ne_true (h.unit ())

/-- A valid context comparison cannot omit the specified cover. -/
theorem lost_cover :
    ¬ Coverage.Preserves (coverage ℤ) { coverage ℤ with chosen := fun _ => False }
      (OnArrows.identity _) id :=
  fun h => h.chosen cover rfl

/-- Realization naturality alone cannot compensate for loss of an axis reading. -/
theorem lost_axis (m : Mode) :
    ¬ RealMap.Preserves (f := OnArrows.identity (names ℤ).Arrow)
      (RealMap.identity m realizationTypes) realization
      { realization with axes := fun _ _ => False } id :=
  fun h => h.axis () false trivial

/-- The second endomorphism can act by an idempotent while the identity stays fixed. -/
def otherAction : Realization Bool (fun _ _ : Unit => Bool) realizationTypes :=
  { realization with push := fun u x => u && x }

/-- This alternative is itself a lawful realization with the very same readings. -/
theorem otherAction_valid : otherAction.Valid arrows base.member where
  selected _ _ _ _ := trivial
  supports _ _ _ := id
  axes _ _ := id
  observables _ _ := id
  push_unit _ x := by cases x <;> rfl
  axis_unit _ _ := rfl
  pull_unit _ _ := rfl
  push_mul f g x := by cases f <;> cases g <;> cases x <;> rfl
  axis_mul _ _ _ := rfl
  pull_mul _ _ _ := rfl

/-- Testing just the endpoints or the identity fails to detect this change of action. -/
theorem second_arrow_rejected (m : Mode) :
    ¬ RealMap.Preserves (f := OnArrows.identity (names ℤ).Arrow)
      (RealMap.identity m realizationTypes) realization otherAction id := by
  intro h
  have p := h.push (i := ()) (j := ()) false true
  cases m <;> exact Bool.false_ne_true p.symm

variable {R S : Type} [CommRing R] [CommRing S]

/-- Any coefficient homomorphism, with the canonical coordinate comparison. -/
def chartMap (m : Mode) (b : R →+* S) :
    RawMap m (OnArrows.identity (names R).Arrow) (names R).chart (names S).chart R S :=
  ⟨b, fun _ => m.identity chart⟩

/-- Both polynomial tuples are transported on the free ring. -/
theorem chartMap_valid (m : Mode) (b : R →+* S) :
    (chartMap m b).Preserves (raw R) (raw S) where
  labels _ _ := rfl
  relations i _ := (chartMap m b).variable_apply i ()
  images {i _} _ x := (chartMap m b).variable_apply i x

/-- The generator X cannot be replaced by zero before taking the quotient. -/
theorem lost_generator (m : Mode) :
    ¬ (chartMap m (RingHom.id ℤ)).Preserves (raw ℤ)
      { raw ℤ with relation := fun _ _ => 0 } := by
  intro h
  have e := h.relations () ()
  exact MvPolynomial.X_ne_zero ()
    (((chartMap m (RingHom.id ℤ)).variable_apply () ()).symm.trans e)

/-- The comparison of all six layers. -/
def comparison (m : Mode) (b : R →+* S) :
    Components (exampleRecord m R) (exampleRecord m S) :=
  ⟨collapse, LawMap.identity laws, ⟨OnArrows.identity _, fun _ => RingEquiv.refl ℤ⟩,
    chartMap m b, RealMap.identity _ _⟩

/-- All directions, readings and actual context arrows satisfy their corresponding tests. -/
theorem comparison_valid (m : Mode) (b : R →+* S) : (comparison m b).Valid where
  base := collapse_valid
  law := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => id, fun _ _ _ _ => id,
    fun _ => rfl,
    fun _ _ _ => id, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩, fun _ _ => id,
    fun _ => id, fun _ _ => rfl⟩
  sensors := Sensors.preserves_id sensors
  context := ⟨OnArrows.preserves_id _, fun _ _ => rfl, fun _ _ => rfl⟩
  coverage := ⟨fun _ _ => id, fun _ _ => id, fun _ => id⟩
  raw := chartMap_valid m b
  realization := RealMap.preserves_id m realization

/-- Use the first projection of the integer product as coefficient comparison. -/
def projection (m : Mode) : exampleRecord m (ℤ × ℤ) ⟶ exampleRecord m ℤ :=
  ⟨comparison m (RingHom.fst ℤ ℤ), comparison_valid m _⟩

/-- Exchange the two local data, keeping all coordinates, polynomials and readings fixed. -/
def exchange : RawMap .explicit (OnArrows.identity (names (ℤ × ℤ)).Arrow)
    (names (ℤ × ℤ)).chart (names ℤ).chart (ℤ × ℤ) ℤ :=
  ⟨RingHom.fst ℤ ℤ, fun _ =>
    (⟨Equiv.refl _, fun _ => Equiv.swap false true, Equiv.refl _⟩ : Renaming chart chart)⟩

/-- The local-data exchange does not change any of the free-polynomial tests. -/
theorem exchange_valid : exchange.Preserves (raw (ℤ × ℤ)) (raw ℤ) where
  labels _ _ := rfl
  relations i _ := exchange.variable_apply i ()
  images {i _} _ x := exchange.variable_apply i x

/-- The same directed projection with a genuinely different raw comparison. -/
def exchanged : exampleRecord .explicit (ℤ × ℤ) ⟶ exampleRecord .explicit ℤ :=
  let h := (projection .explicit).property
  ⟨{ (projection .explicit).val with raw := exchange },
    h.base, h.law, h.sensors, h.context, h.coverage, exchange_valid, h.realization⟩

/-- This choice survives in the explicit category, unlike an auxiliary invariant choice. -/
theorem exchange_distinct : exchanged ≠ projection .explicit := by
  intro h
  letI := (exampleRecord .explicit (ℤ × ℤ)).data.ring
  letI := (exampleRecord .explicit ℤ).data.ring
  have p := congrArg (fun f : exampleRecord .explicit (ℤ × ℤ) ⟶ exampleRecord .explicit ℤ =>
    (f.val.raw.atChart ()).data () false) h
  exact Bool.false_ne_true (p.symm.trans (Equiv.swap_apply_left false true))

/-- The three independent directed components all identify points. -/
theorem noninjective (m : Mode) :
    letI := (exampleRecord m (ℤ × ℤ)).data.ring
    letI := (exampleRecord m ℤ).data.ring
    ¬ Function.Injective (projection m).val.base.source ∧
    ¬ Function.Injective (projection m).val.base.objects.obj ∧
    ¬ Function.Injective ((projection m).val.raw.coefficient : (ℤ × ℤ) → ℤ) := by
  refine ⟨fun h => Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl),
    fun h => Bool.false_ne_true (congrArg Prod.snd (h
      (a₁ := (marked false true, false)) (a₂ := (marked false true, true)) rfl)), ?_⟩
  intro h
  exact zero_ne_one (congrArg Prod.snd (h (a₁ := (0, 0)) (a₂ := (0, 1)) rfl))

/-- Noninvertibility is witnessed in the actual category, independently of the raw mode. -/
theorem projection_not_iso (m : Mode) : ¬ IsIso (projection m) := by
  intro h
  letI := h
  have e := congrArg (fun a : exampleRecord m (ℤ × ℤ) ⟶ exampleRecord m (ℤ × ℤ) =>
    a.val.base.source) (IsIso.hom_inv_id (projection m))
  apply Bool.false_ne_true
  exact (congrFun e false).symm.trans (congrFun e true)

end SHIGURE.Reconstruction.Geometry.Examples
