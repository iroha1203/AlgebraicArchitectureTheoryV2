import Formal.SHIGURE.Part7.LocalReconstruction.BusyOperations

/-! # Reconstruction of the full Busy record

## Implementation notes

The local record of Theorem 22.2a(3) has separate slots for the three
parameters, the membership table, every ambient operation and observation,
and the graphs with a Busy source or target. Conditions test the original
formulas and factorizations. Neither closure nor the coefficient residual
is assumed. Assembly derives them by the universal application test and
recovers the actual candidates of Part 3, including preservation of words.
-/

universe u

namespace SHIGURE.Reconstruction.Phase

open ConstrainedChanges.PhaseLedger

noncomputable section

variable {R : Type u} [CommRing R]

/-- The three singleton readings in the named order of Example 8.15. -/
def parameters (a : Tables (fun _ : Fin 3 => R)) : Parameters R :=
  ⟨a.value 0, a.value 1, a.value 2⟩

/-- The ambient data with primitive formulas validated independently of closure. -/
@[ext] structure Raw (R : Type u) [CommRing R] where
  /-- Named primitive parameter observations. -/
  slots : Tables (fun _ : Fin 3 => R)
  /-- Both signs of every Busy membership test. -/
  membership : Tables (fun _ : Σ A : CommAlgCat.{u} R, Fin 3 → A => Prop)
  /-- Initialization tables. -/
  start : Polynomial.Graph R (Fin 2) (Fin 3)
  /-- Idle update tables. -/
  idle : Polynomial.Graph R (Fin 3) (Fin 2)
  /-- Ambient Busy update tables. -/
  busy : Polynomial.Graph R (Fin 4) (Fin 3)
  /-- Ambient finish tables. -/
  stop : Polynomial.Graph R (Fin 3) (Fin 2)
  /-- Idle observation tables. -/
  idleRead : Polynomial.Graph R (Fin 2) (Fin 1)
  /-- Ambient Busy observation tables. -/
  busyRead : Polynomial.Graph R (Fin 3) (Fin 1)
  /-- Test the original state law at each membership slot. -/
  law_iff (A : CommAlgCat.{u} R) (x : Fin 3 → A) :
    membership.value ⟨A, x⟩ ↔
      law A (Parameters.map R (algebraMap R A) (parameters slots)) (triple x) = 0
  /-- Validate the initialization formula on all ambient inputs. -/
  start_eq : start = acquire R
  /-- Validate the idle update at the observed parameters. -/
  idle_eq : idle = idleUpdate (parameters slots)
  /-- Validate the ambient Busy update independently of its restricted graph. -/
  busy_eq : busy = update (parameters slots)
  /-- The interpolation formula retains the explicitly observed coefficient. -/
  stop_eq : stop = release (parameters slots)
  /-- The original observation on the idle carrier. -/
  idleRead_eq : idleRead = observeIdle R
  /-- The original observation on the ambient Busy space. -/
  busyRead_eq : busyRead = observeBusy R

namespace Raw

/-- Read all finite parameter, membership and ambient graph observations. -/
def read (p : Parameters R) : Raw R where
  slots := Tables.read (vec3 p.delta p.mu p.rho)
  membership := Tables.read fun z =>
    law z.1 (Parameters.map R (algebraMap R z.1) p) (triple z.2) = 0
  start := acquire R
  idle := idleUpdate p
  busy := update p
  stop := release p
  idleRead := observeIdle R
  busyRead := observeBusy R
  law_iff _ _ := Iff.rfl
  start_eq := rfl
  idle_eq := rfl
  busy_eq := rfl
  stop_eq := rfl
  idleRead_eq := rfl
  busyRead_eq := rfl

/-- Simp recovers the original parameter tuple from its slots even when coefficients vanish. -/
@[simp] theorem parameters_read (p : Parameters R) : parameters (read p).slots = p := rfl

/-- Simp cancels reading after parameter extraction and leaves the entire ambient record. -/
@[simp] theorem read_parameters (W : Raw R) : read (parameters W.slots) = W := by
  apply Raw.ext
  · apply Tables.ext
    intro i
    fin_cases i <;> rfl
  · apply Tables.ext
    rintro ⟨A, x⟩
    exact propext (W.law_iff A x).symm
  · exact W.start_eq.symm
  · exact W.idle_eq.symm
  · exact W.busy_eq.symm
  · exact W.stop_eq.symm
  · exact W.idleRead_eq.symm
  · exact W.busyRead_eq.symm

/-- The actual membership table is an equation domain in the reconstructed category. -/
def domain (W : Raw R) : Equation.Domain R where
  presentation := state (parameters W.slots)
  membership := W.membership
  exactness A x := (W.law_iff A x).trans (holds_state_iff (parameters W.slots) x).symm

end Raw

/-- A graph record retains every factorization with a Busy source or target. -/
structure Record (R : Type u) [CommRing R] where
  /-- Primitive ambient observations and parameters. -/
  raw : Raw R
  /-- Initialization outputs a valid Busy state. -/
  start : Equation.Graph (free R 2) raw.domain.presentation
  /-- Application preserves the Busy carrier on all test algebras. -/
  busy : Equation.Graph (withInput (parameters raw.slots)) raw.domain.presentation
  /-- Finish is recorded on the actual solution tuples. -/
  stop : Equation.Graph raw.domain.presentation (free R 2)
  /-- The observation on Busy is likewise retained on the solution tuples. -/
  busyRead : Equation.Graph raw.domain.presentation (free R 1)
  /-- Agreement with the initialization graph on its source. -/
  start_factor : start.Factors raw.start
  /-- Agreement with the named ambient application. -/
  busy_factor : busy.Factors raw.busy
  /-- Agreement with the named ambient finish. -/
  stop_factor : stop.Factors raw.stop
  /-- Agreement with the ambient observation. -/
  busyRead_factor : busyRead.Factors raw.busyRead

namespace Record

/-- Factorizations of a fixed ambient record are unique at all inputs. -/
@[ext] theorem ext {V W : Record R} (h : V.raw = W.raw) : V = W := by
  obtain ⟨v, a, b, c, d, ha, hb, hc, hd⟩ := V
  obtain ⟨w, a', b', c', d', ha', hb', hc', hd'⟩ := W
  change v = w at h
  subst w
  cases ha.unique ha'
  cases hb.unique hb'
  cases hc.unique hc'
  cases hd.unique hd'
  rfl

/-- The local record supplies the application factorization with its actual formula. -/
theorem factor (W : Record R) : W.busy.Factors (update (parameters W.raw.slots)) :=
  W.raw.busy_eq ▸ W.busy_factor

/-- Assemble the Part 3 candidate from the parameter observations and the
universal application test, retaining all permitted words. -/
def assemble (W : Record R) : Candidate R :=
  ⟨parameters W.raw.slots, (factors_iff_words _).mp ⟨W.busy, W.factor⟩⟩

/-- Read the full record by factoring the original candidate formulas. -/
def read (c : Candidate R) : Record R := by
  let a := acquire_factors c.val
  let b := (factors_iff_words c.val).mpr c.property
  let d := free_factors (state c.val) (release c.val)
  let e := free_factors (state c.val) (observeBusy R)
  exact ⟨Raw.read c.val, a.choose, b.choose, d.choose, e.choose,
    a.choose_spec, b.choose_spec, d.choose_spec, e.choose_spec⟩

/-- Simp cancels assembly after reading and leaves the candidate with all its named parameters. -/
@[simp] theorem assemble_read (c : Candidate R) : (read c).assemble = c := rfl

/-- Simp cancels reading after assembly and leaves the record with every factorization graph. -/
@[simp] theorem read_assemble (W : Record R) : read W.assemble = W :=
  ext W.raw.read_parameters

/-- Theorem 22.2a(3), Busy example. The original semantic candidates and the
admissible finite records with all ambient designations are in bijection. -/
def equiv (R : Type u) [CommRing R] : Candidate R ≃ Record R where
  toFun := read
  invFun := assemble
  left_inv := assemble_read
  right_inv := read_assemble

/-- The unit condition on the two observed slots recovers the third singleton value. -/
theorem unit_coefficient (W : Record R) (hδ : IsUnit (W.raw.slots.value 0))
    (hμ : IsUnit (W.raw.slots.value 1)) : W.raw.slots.value 2 = 1 :=
  rho_eq_one (parameters W.raw.slots) hδ hμ W.factor

end Record

end

end SHIGURE.Reconstruction.Phase
