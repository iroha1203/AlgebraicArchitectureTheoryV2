import Formal.SHIGURE.Part6.IntegerSmithNormalForm.PairChange
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.SmithNormalForm
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Bézout reduction over a principal ideal domain (Lemma 19.6)

## Implementation notes

For a pivot `a` and an entry `b` it fails to divide, the given coefficients
`x, y` form a common divisor `g = x * a + y * b`. The second row of the
two-by-two change is `(-b/g, a/g)`. Exact division suffices for these
entries and also implements the divisibility test via `Arithmetic.divides`.
Using `DvdNotUnit` for termination expresses the strict growth of principal
ideals without requiring a Euclidean function or a choice of normal associates.

The effective construction takes the two arithmetic operations explicitly.
Using mathlib's chosen generator of the two-generated ideal in that path
would prevent evaluation. Only the existence proof chooses these operations
and decidable equality classically.
-/

namespace SHIGURE.Smith

universe u
variable {R : Type u} [CommRing R] [IsDomain R] {m n : ℕ}

/-- The block in the Bézout step of Lemma 19.6 has determinant one.
The two quotient identities allow cancellation of the nonzero generator. -/
private theorem bezout_det {a b g x y c d : R} (hg : g ≠ 0)
    (he : x * a + y * b = g) (hc : c * g = b) (hd : d * g = a) :
    x * d - y * (-c) = 1 := by
  apply mul_right_cancel₀ hg
  rw [mul_neg, sub_neg_eq_add, add_mul, mul_assoc, hd, mul_assoc, hc, he, one_mul]

section Effective

variable (quot : R → R → R) (hexact : ∀ a b, a ∣ b → quot b a * a = b)
    (bezout : R → R → R × R)
    (hbezout : ∀ a b, let g := (bezout a b).1 * a + (bezout a b).2 * b; g ∣ a ∧ g ∣ b)

/-- A bad column entry in Lemma 19.6 yields a strict divisor of the pivot.
If the old pivot divided the new generator, it would also divide the entry. -/
private def improveBezout (A : Mat R (m+1) (n+1)) (i : Fin (m+1))
    (ha : A 0 0 ≠ 0) (h : ¬ A 0 0 ∣ A i 0) :
    Result A (fun B => B 0 0 ≠ 0 ∧ DvdNotUnit (B 0 0) (A 0 0)) := by
  let p := bezout (A 0 0) (A i 0)
  let g := p.1 * A 0 0 + p.2 * A i 0
  have hd : g ∣ A 0 0 ∧ g ∣ A i 0 := hbezout _ _
  have hg := ne_zero_of_dvd_ne_zero ha hd.1
  have det := bezout_det hg (show p.1 * A 0 0 + p.2 * A i 0 = g from rfl)
    (hexact _ _ hd.2) (hexact _ _ hd.1)
  refine ⟨_, Transform.pairRows A 0 i p.1 p.2 (-(quot (A i 0) g)) (quot (A 0 0) g)
    (off_pivot h).symm det, ?_⟩
  rw [pairRows_left]
  exact ⟨hg, dvdNotUnit_of_dvd_of_not_dvd hd.1 fun e => h (e.trans hd.2)⟩

variable [IsPrincipalIdealRing R]

/-- The pivot strategy of Lemma 19.6 uses the PID ascending chain condition
for termination and accepts every nonzero associate in (19.4). -/
def pidStrategy : Strategy R where
  quot := quot
  exact_mul := hexact
  normal := fun a => a ≠ 0
  factor := fun _ => 1
  normalize := fun _ ha => by simpa only [Units.val_one, one_mul] using ha
  nonzero := fun _ ha => ha
  smaller := DvdNotUnit
  wf := wellFounded_dvdNotUnit
  improve := improveBezout quot hexact bezout hbezout

/-- Read the normalization of `pidStrategy` as the nonvanishing in (19.4). -/
theorem pid_normal (a : R) : (pidStrategy quot hexact bezout hbezout).normal a ↔ a ≠ 0 :=
  Iff.rfl

/-- Identify the quotient used by `pidStrategy` for elimination and (19.5). -/
theorem pid_quot (a b : R) : (pidStrategy quot hexact bezout hbezout).quot a b = quot a b :=
  rfl

/-- Effective Lemma 19.6 with the supplied exact quotient and Bézout coefficients.
Decidable equality also suffices for divisibility testing with this quotient. -/
def pidForm [DecidableEq R] (A : Mat R m n) :
    Form (pidStrategy quot hexact bezout hbezout).toArithmetic A :=
  (pidStrategy quot hexact bezout hbezout).reduce A

end Effective

omit [IsDomain R] in
/-- Exact division for the existence part of Lemma 19.6.
Away from divisible pairs, any output suffices for `Arithmetic.divides`. -/
private theorem exists_quotient (b a : R) : ∃ q : R, a ∣ b → q * a = b := by
  by_cases h : a ∣ b
  · obtain ⟨q, hq⟩ := h
    exact ⟨q, fun _ => (mul_comm q a).trans hq.symm⟩
  · exact ⟨0, fun hd => (h hd).elim⟩

variable [IsPrincipalIdealRing R]

omit [IsDomain R] in
/-- The PID hypothesis of Lemma 19.6 supplies a generator in the span
of the two entries and hence coefficients for `pidStrategy`. -/
private theorem exists_bezout (a b : R) :
    ∃ p : R × R, let g := p.1 * a + p.2 * b; g ∣ a ∧ g ∣ b := by
  obtain ⟨x, y, he⟩ := IsBezout.gcd_eq_sum a b
  refine ⟨(x, y), ?_⟩
  change (x * a + y * b) ∣ a ∧ (x * a + y * b) ∣ b
  rw [he]
  exact ⟨IsBezout.gcd_dvd_left a b, IsBezout.gcd_dvd_right a b⟩

/-- Choose the arithmetic for (19.4) over any PID, including those
for which no computational procedures are specified in Lemma 19.6. -/
noncomputable def classicalPidStrategy (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : Strategy R :=
  pidStrategy (fun b a => (exists_quotient b a).choose)
    (fun a b => (exists_quotient b a).choose_spec)
    (fun a b => (exists_bezout a b).choose)
    (fun a b => (exists_bezout a b).choose_spec)

/-- A choice of both changes of basis and the chain of (19.4) for every PID matrix. -/
noncomputable def classicalPidForm (A : Mat R m n) :
    Form (classicalPidStrategy R).toArithmetic A := by
  classical
  exact (classicalPidStrategy R).reduce A

/-- Lemma 19.6, equation (19.4). Over any PID the nonzero factors form a
divisibility chain, padded with zeros in all remaining rows and columns.
Both size bounds allow rank zero, including matrices with an empty dimension. -/
theorem exists_smith_normal_form (A : Mat R m n) :
    ∃ (U : GL R m) (V : GL R n) (r : ℕ) (d : Fin r → R),
      r ≤ m ∧ r ≤ n ∧ (∀ i, d i ≠ 0) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      ∀ i j, (U.val * A * V.val) i j = if i.val = j.val then
        (if h : i.val < r then d ⟨i.val, h⟩ else 0) else 0 := by
  let f := classicalPidForm A
  exact ⟨f.change.left, f.change.right, f.diag.rank, f.diag.entries, f.diag.rows,
    f.diag.cols, f.diag.entry_ne_zero, f.diag.chain, f.equation⟩

end SHIGURE.Smith
