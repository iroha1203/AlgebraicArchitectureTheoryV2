import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Dual criteria for finite measurements

Corollary 21.5. The dual of a linear map records its rows independently
of any choice of coordinates.

## Implementation notes

Apply the annihilator identities for an intersection and for a finite
infimum from mathlib. Only the latter uses finiteness. The restriction
in (21.6) is precomposition with the submodule inclusion. No finiteness
assumption is imposed on the input, output or known value space.
-/

namespace SHIGURE.Correction

open Module Query Query.Decision

/-- The kernel of any product of linear readings is the intersection
of their kernels, including for an infinite or empty selection. -/
theorem measurement_ker {k X J : Type*} [CommRing k] [AddCommGroup X] [Module k X]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module k (A j)]
    (q : ∀ j, X →ₗ[k] A j) (s : Set J) :
    (measurement q s).ker = ⨅ j : s, (q j.val).ker :=
  LinearMap.ker_pi (fun j : s => q j.val)

variable {R V W : Type*} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (N : Submodule R V) (C : V →ₗ[R] W)

variable {J : Type*} (q : J → Dual R V) (s : Set J) [Finite s]

/-- The annihilator of the common kernel is the ordinary algebraic
span of the selected functionals. -/
theorem annihilator_measurement :
    (measurement q s).ker.dualAnnihilator =
      Submodule.span R (Set.range fun j : s => q j.val) := by
  rw [measurement_ker, Subspace.dualAnnihilator_iInf_eq,
    Submodule.span_range_eq_iSup]
  exact iSup_congr fun j => (q j.val).range_dualMap_eq_dualAnnihilator_ker.symm.trans
    (q j.val).range_dualMap_dual_eq_span_singleton

omit [Finite s] in
/-- The map into a product after restriction has the same kernel as
testing all the restrictions. This part also holds for infinite menus. -/
theorem restricted_ker :
    (measurement (fun j => (q j).comp N.subtype) s).ker ≤ (C.comp N.subtype).ker ↔
      N ⊓ (measurement q s).ker ≤ C.ker := by
  exact ⟨fun h v hv => h (show (⟨v, hv.1⟩ : N) ∈
    (measurement (fun j => (q j).comp N.subtype) s).ker from hv.2),
    fun h n hn => h ⟨n.property, hn⟩⟩

/-- Equation (21.6) in arbitrary dimension. The range on the right
consists of all functionals on the output pulled back along C on N. -/
theorem kernel_iff_span :
    N ⊓ (measurement q s).ker ≤ C.ker ↔
      (C.comp N.subtype).dualMap.range ≤
        Submodule.span R (Set.range fun j : s => (q j.val).comp N.subtype) := by
  rw [← restricted_ker, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← annihilator_measurement (fun j => (q j).comp N.subtype) s,
    Subspace.dualAnnihilator_le_dualAnnihilator_iff]

variable {I : Type*} [AddCommGroup I] [Module R I] (L : V →ₗ[R] I)

/-- Row inclusion with the known rows retained, valid for every
representation of the known information. -/
theorem kernel_iff_rows :
    L.ker ⊓ (measurement q s).ker ≤ C.ker ↔
      C.dualMap.range ≤
        L.dualMap.range ⊔ Submodule.span R (Set.range fun j : s => q j.val) := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← annihilator_measurement q s, ← Subspace.dualAnnihilator_inf_eq,
    Subspace.dualAnnihilator_le_dualAnnihilator_iff]

variable {H Y : Type*} [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y]
  (E : Correction R V H Y) (a : I) {x : {v // L v = a}} (sol : E.Solvable x.val)

include sol in
/-- Decision version of the row-space test in Corollary 21.5. -/
theorem decision_rows :
    Selects (observe (ask {v | L v = a} q) s) (fun v => E.Decision v.val) ↔
      E.direction.dualMap.range ≤
        L.dualMap.range ⊔ Submodule.span R (Set.range fun j : s => q j.val) :=
  (E.decides_iff q (known L a) sol s).trans (kernel_iff_rows E.direction q s L)

include sol in
/-- Numerical version of the row-space test with the same known rows. -/
theorem numerical_rows :
    Selects (observe (ask {v | L v = a} q) s) (fun v => E.Valid v.val) ↔
      E.B.dualMap.range ≤
        L.dualMap.range ⊔ Submodule.span R (Set.range fun j : s => q j.val) :=
  (E.corrects_iff q (known L a) sol s).trans (kernel_iff_rows E.B q s L)

end SHIGURE.Correction
