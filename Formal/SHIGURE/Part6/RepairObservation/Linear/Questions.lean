import Formal.SHIGURE.Part6.RepairObservation.Linear.Kernel
import Mathlib.LinearAlgebra.Pi

/-! # Static measurements with arbitrary index sets

Section 21.3 and Setting 21.22. Linear forms and additive observations
with different codomains share the same product construction.

## Implementation notes

We use the subtype of queried indices for an arbitrary set. Restriction
to a finset occurs only in the cost formulas. The output of the product
map has the same dependent function type as the record of replies used
by the deterministic procedures.
-/

namespace SHIGURE.Correction

open Query Query.Decision

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {J : Type*} {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]

/-- A query restricted to the actual input family. -/
abbrev ask (F : Set V) (q : ∀ j, V →ₗ[R] A j) (j : J) (v : F) : A j :=
  q j v.val

variable (q : ∀ j, V →ₗ[R] A j)

/-- Section 21.3. Product of all selected linear readings. -/
def measurement (s : Set J) : V →ₗ[R] (∀ j : s, A j.val) :=
  LinearMap.pi fun j : s => q j.val

/-- The product records exactly the replies observed in a static experiment. -/
theorem measurement_apply (F : Set V) (s : Set J) (v : F) :
    measurement q s v.val = observe (ask F q) s v := rfl

/-- A direction is hidden when every selected reading vanishes on it. -/
theorem measurement_zero (s : Set J) (v : V) :
    v ∈ (measurement q s).ker ↔ ∀ j ∈ s, q j v = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j j.property⟩

/-- More readings can only reduce the hidden module. -/
theorem ker_anti {s t : Set J} (st : s ⊆ t) :
    (measurement q t).ker ≤ (measurement q s).ker :=
  fun v h => (measurement_zero q s v).mpr fun j hj =>
    (measurement_zero q t v).mp h j (st hj)

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- Equation (21.7), the admissible finite sets for a fixed linear output. -/
abbrev covers (N : Submodule R V) (C : V →ₗ[R] W) (s : Finset J) : Prop :=
  N ⊓ (measurement q (s : Set J)).ker ≤ C.ker

/-- The kernel test can be checked point by point on the common kernel. -/
theorem covers_iff (N : Submodule R V) (C : V →ₗ[R] W) (s : Finset J) :
    covers q N C s ↔ ∀ n ∈ N, (∀ j ∈ s, q j n = 0) → C n = 0 :=
  ⟨fun h n hn hq => h ⟨hn, (measurement_zero q s n).mpr hq⟩,
    fun h n hn => h n hn.1 ((measurement_zero q s n).mp hn.2)⟩

/-- The admissible finite sets are upward closed. -/
theorem covers_mono {N : Submodule R V} {C : V →ₗ[R] W} {s t : Finset J}
    (st : s ⊆ t) (h : covers q N C s) : covers q N C t :=
  (inf_le_inf_left _ (ker_anti q (show (s : Set J) ⊆ (t : Set J) from st))).trans h

end SHIGURE.Correction
