import Formal.SHIGURE.Part6.RepairObservation.Conservation.Target
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeDisk

/-! # Equivalent repair groupoids can fail a prescribed numerical target

## Implementation notes

The two copies of ℤ in degrees zero and one are connected by the
identity. Thus between any two corrections there is precisely one
reidentification. The zero cochain map is an equivalence on all repair
groupoids, yet no numerical image can equal the prescribed integer one.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target.Example
open CategoryTheory Recovery HomologicalComplex ConstrainedChanges

/-- Use the identity summand of Theorem 11.12 on the integers. -/
abbrev complex : CochainComplex Ab.{0} ℕ := Subdivision.Split.disk ℤ

/-- The vertex differential in this presentation has no kernel. -/
theorem identity (x : complex.X 0) : complex.d 0 1 x = (x : ℤ) :=
  ConcreteCategory.congr_hom (Subdivision.Split.disk_d ℤ 0) x

/-- The operation sending every correction and label to zero. -/
abbrev comparison : complex ⟶ complex := 0

/-- The zero source correction. -/
def origin : Object complex 0 := ⟨0, (map_zero _).trans neg_zero.symm⟩

/-- The target asks for the numerical correction one. -/
def target : Object complex (comparison.f 2 0) :=
  ⟨(1 : ℤ), by change (_ : PUnit) = _; exact Subsingleton.elim _ _⟩

variable {δ : complex.X 2}

/-- Translation by the difference is the unique arrow between corrections. -/
def move (a b : Object complex δ) : a ⟶ b :=
  ⟨b.value - a.value, by rw [identity, add_comm, sub_add_cancel]⟩

/-- A triangle cannot hide any additional choice of label in this example. -/
theorem unique (a b : Object complex δ) (f g : a ⟶ b) : f = g := by
  apply Move.ext
  have e := add_left_cancel (f.target.symm.trans g.target)
  rw [identity, identity] at e
  exact e

/-- The comparison is an equivalence on the full groupoid, at every defect. -/
theorem equivalence (δ : complex.X 2) : (Recovery.compare comparison δ).IsEquivalence where
  full := ⟨fun {a b} f => ⟨move a b, unique _ _ _ f⟩⟩
  faithful := ⟨fun {a b} f g _ => unique a b f g⟩
  essSurj := ⟨fun k => by
    let a : Object complex δ := ⟨0, by change (_ : PUnit) = _; exact Subsingleton.elim _ _⟩
    exact ⟨a, ⟨asIso (move _ k)⟩⟩⟩

/-- Hence even the three cohomology conditions of Theorem 11.22 hold. -/
theorem low :
    IsIso (homologyMap comparison 0) ∧ IsIso (homologyMap comparison 1) ∧
      Mono (homologyMap comparison 2) :=
  (criterion comparison).mp fun δ _ => equivalence δ

/-- The chosen source correction can reach the target using label one. -/
def liftOne : EndpointFiber (Recovery.compare comparison 0) target :=
  endpointFiberObj (Recovery.compare comparison 0) target origin
    (asIso (move _ target))

/-- The actual endpoint answer is correct, whereas a failure report is incorrect. -/
theorem valid_lift :
    Valid (Recovery.compare comparison 0) target (some ⟨target,liftOne⟩) ∧
      ¬ Valid (Recovery.compare comparison 0) target none :=
  success target liftOne

/-- The full fiber obstruction vanishes while the strict numerical obstruction does not. -/
theorem contrast :
    Recovery.Cone.obstruction comparison origin.closed target = 0 ∧
      strictClass comparison origin.closed target ≠ 0 := by
  letI := equivalence 0
  refine ⟨(Recovery.nonempty_iff comparison target origin.closed).mp
    (lifts (Recovery.compare comparison 0) target), ?_⟩
  rw [Ne, strict_zero_iff]
  rintro ⟨a⟩
  exact (zero_ne_one : (0 : ℤ) ≠ 1) a.property.2

end SHIGURE.Ariadne.Conservation.Target.Example
