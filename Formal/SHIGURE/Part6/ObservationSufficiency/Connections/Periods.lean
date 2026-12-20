import Formal.SHIGURE.Part5.Diagnostics.PeriodSpan
import Formal.SHIGURE.Part5.Diagnostics.PeriodAdjoint
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Formal.SHIGURE.Part6.ObservationSufficiency.Sections

/-! # Periods as observations of diagnostic classes

Section 20.5 and Theorem 16.15.

## Implementation notes

Cycles are specified before reading a class. Under a comparison the
class moves forward and the probe moves backward. This gives the
commutation required by Construction 20.1 for a varying family.
Sufficiency for the zero test alone already implies separation on
the whole cohomology space by translation to the zero class.
-/

noncomputable section

open CategoryTheory HomologicalComplex Module
namespace SHIGURE.Query.Periods

open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period

universe u v
variable {k : Type v} [Field k] {D D' : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}

/-- A single linear reading, defined on actual cohomology classes. -/
def probe (z : Cycle D n) : Dual k (D.homology n) :=
  dualHomologyEquiv D n (chainClass _ n z)

/-- The linear reading is the period of the specified dual cycle. -/
theorem probe_apply (z : Cycle D n) (x : D.homology n) :
    probe z x = pairing D n x (chainClass _ n z) := rfl

/-- A comparison pulls back the probe and preserves the observed value. -/
theorem probe_natural (f : D ⟶ D') (z : Cycle D' n) (x : D.homology n) :
    probe z (homologyMap f n x) = probe (mapCycle (dualChainMap f) n z) x := by
  rw [probe_apply, adjoint, homologyMap_chainClass, probe_apply]

section Comparisons

variable {U : Type*} [Category U] (A : U ⥤ CochainComplex (ModuleCat.{u} k) ℤ)

/-- The actual source of the linear reading in a family of diagnostics. -/
abbrev classes (n : ℤ) : U ⥤ Type u :=
  A ⋙ homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) n ⋙ forget _

variable (x : (classes A n).sections) (z : ∀ i, Cycle (A.obj i) n)
  (pull : ∀ {i j} (f : i ⟶ j), mapCycle (dualChainMap (A.map f)) n (z j) = z i)

/-- Construction 20.1 with the commuting reading furnished by Theorem 16.15. -/
def reading (pull : ∀ {i j} (f : i ⟶ j),
    mapCycle (dualChainMap (A.map f)) n (z j) = z i) :
    ((Functor.const U).obj k).sections :=
  readSection x (fun i => probe (z i))
    (fun f y => (probe_natural (A.map f) _ y).trans (by rw [pull f]))

include pull in
/-- The section at each object is the prescribed period. -/
theorem reading_apply (i : U) : (reading A x z pull).val i =
    pairing _ n (x.val i) (chainClass _ n (z i)) := rfl

/-- Construction 20.1 for compatible dual homology classes. The chosen
family need not have strictly compatible cycle representatives. -/
def readingOfClasses (w : ∀ i, (dualChain (A.obj i)).homology n)
    (compat : ∀ {i j} (f : i ⟶ j),
      homologyMap (dualChainMap (A.map f)) n (w j) = w i) :
    ((Functor.const U).obj k).sections :=
  readSection x (fun i y => pairing (A.obj i) n y (w i))
    (fun f y => (adjoint (A.map f) n y _).trans (by rw [compat f]))

/-- Evaluating the resulting reading uses the prescribed class itself. -/
theorem readingOfClasses_apply (w : ∀ i, (dualChain (A.obj i)).homology n)
    (compat : ∀ {i j} (f : i ⟶ j),
      homologyMap (dualChainMap (A.map f)) n (w j) = w i) (i : U) :
    (readingOfClasses A x w compat).val i = pairing _ n (x.val i) (w i) := rfl

end Comparisons

variable {J : Type*} (z : J → Cycle D n)

/-- A product of the permitted linear queries. -/
def readings : D.homology n →ₗ[k] (J → k) := LinearMap.pi fun j => probe (z j)

/-- Coordinates of a product reading. -/
theorem readings_apply (x : D.homology n) (j : J) : readings z x j = probe (z j) x := rfl

variable [FiniteDimensional k (D.X n)]

/-- The family is sufficient for testing the zero class precisely when
the selected dual homology classes span. -/
theorem sufficient_iff_span :
    Sufficient (readings z) (fun x => x = 0) ↔
      Submodule.span k (Set.range (fun j => chainClass _ n (z j))) = ⊤ := by
  rw [← separates_iff_span D n z]
  constructor
  · intro h x hx
    have e : readings z x = readings z 0 :=
      (show readings z x = 0 from funext hx).trans (map_zero _).symm
    exact (Iff.of_eq (h e)).mpr rfl
  · intro h x y e
    have he := sub_eq_zero.mp (h (x - y) (fun j =>
      show probe (z j) (x - y) = 0 by
        rw [map_sub, sub_eq_zero]
        exact congrFun e j))
    rw [he]

/-- Any comparison preserving and reflecting zero at the specified
classes gives sufficiency for the original feasibility predicate. -/
theorem sufficient_of_comparison {V : Type*} (feasible : V → Prop) (ob : V → D.homology n)
    (comp : ∀ v, feasible v ↔ ob v = 0)
    (spans : Submodule.span k (Set.range (fun j => chainClass _ n (z j))) = ⊤) :
    Sufficient (fun v => readings z (ob v)) feasible := by
  intro v w e
  exact propext ((comp v).trans ((Iff.of_eq ((sufficient_iff_span z).mpr spans e)).trans
    (comp w).symm))

end SHIGURE.Query.Periods
