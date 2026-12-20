import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Comparison
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Components
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Tests

/-! # Integral image decoders in invariant-factor coordinates

Theorems 21.23 and 21.25. Compute the obstruction coordinates of the
same integer system that defines output validity and its actual input
translate. In the absence of a free obstruction build a menu of positive
modulus questions and an explicit Boolean decoder for their replies.

## Implementation notes

The matrix of questions is extracted from the computed unimodular
row change and the original input matrix. The known offset is added
inside the decoder. The row menu uses the same representation as the
finite solver, including when the computed rank is zero. The vanishing
test for directions alone already gives kernel inclusion. Correctness
of the residue zero test at every input also uses the free offset.
-/

namespace SHIGURE.Correction.Integral.Data

open Query Smith IntegerAffineRepair.Obstruction
open scoped Matrix
variable {n p q : ℕ} (P : Data n p q)

/-- Theorem 21.25 for the actual decision decoder of (21.15). Arbitrary
abelian observation groups and arbitrary input subgroups are allowed. -/
theorem decision_iff_rows {G : Type*} [AddCommGroup G] (O : (Fin n → ℤ) →+ G)
    {x : P.F} (sol : P.E.Solvable x.val) :
    Selects (fun v : P.F => O v.val) (fun v => P.E.Decision v.val) ↔
      (∀ i : Fin (rank P.D), ∀ t ∈ P.N, O t = 0 →
        (integerForm P.D).diag.entries i ∣ ((U P.D * P.B) *ᵥ t) (pivot P.D i)) ∧
      ∀ i : Fin q, rank P.D ≤ i.val → ∀ t ∈ P.N, O t = 0 →
        ((U P.D * P.B) *ᵥ t) i = 0 := by
  rw [P.decision_iff O sol]
  exact hidden_iff P.D P.B P.N.toIntSubmodule O

/-- Compile the finite residue family of (21.17) as actual integer
matrix rows with positive moduli, as in Setting 21.22. -/
def residueRows : Effective.Rows ℤ (Fin (rank P.D)) n where
  A := Matrix.of fun i j => (U P.D * P.B) (pivot P.D i) j
  m i := modulus P.D i

/-- None of the generated questions requests an exact integer value. -/
theorem residueRows_positive (i : Fin (rank P.D)) : 0 < P.residueRows.m i :=
  Int.ofNat_lt.mpr (modulus_pos P.D i)

/-- Each generated question returns exactly the corresponding component
of the linear torsion observation in (21.17). -/
theorem residueRows_ask (v : Fin n → ℤ) (i : Fin (rank P.D)) :
    P.residueRows.ask i v = residueReading P.D P.B v i := by
  rw [residueReading_apply]
  rfl

/-- At every hidden increment the residue coordinates vanish by the
actual replies. Vanishing of the free directions gives the remaining
condition of (21.15), independently of the constant term. -/
theorem residue_image (hN : ∀ t ∈ P.N, free P.D (P.B *ᵥ t) = 0) :
    (P.N ⊓ (P.residueRows.observe Finset.univ).ker).map P.B.mulVecLin.toAddMonoidHom ≤
      P.D.mulVecLin.toAddMonoidHom.range := by
  rintro _ ⟨t, ⟨ht, he⟩, rfl⟩
  apply (omega_eq_zero_iff P.D (P.B *ᵥ t)).mp
  refine (omega_zero_iff_parts _ _).mpr ⟨?_, hN t ht⟩
  funext i
  exact (P.residueRows_ask t i).symm.trans
    (congrFun (AddMonoidHom.mem_ker.mp he) ⟨i, Finset.mem_univ _⟩)

/-- The explicit decoder uses only the tuple of actual replies and the
known offset. It works also with a zero-length tuple. -/
def residueAnswer
    (y : ∀ j : (Finset.univ : Finset (Fin (rank P.D))), P.residueRows.Answer j.val) :
    Bool :=
  passes P.D P.b (fun i => y ⟨i, Finset.mem_univ _⟩)

/-- Theorem 21.25. Both stated free tests suffice for the decoder to
give a valid decision on each member of the true translated subgroup. -/
theorem residueAnswer_valid (h₀ : free P.D (P.b + P.B *ᵥ P.v₀) = 0)
    (hN : ∀ t ∈ P.N, free P.D (P.B *ᵥ t) = 0) (v : P.F) :
    P.E.Decision v.val (P.residueAnswer (P.residueRows.observe Finset.univ v.val)) := by
  have h : (fun i => P.residueRows.ask i v.val) = residueReading P.D P.B v.val :=
    funext (P.residueRows_ask v.val)
  change (passes P.D P.b (fun i => P.residueRows.ask i v.val) = true ↔ _)
  rw [h, P.solvable_iff]
  exact passes_on_translate P.D P.B P.b P.v₀ P.N.toIntSubmodule h₀ hN v.val v.property

/-- In row form, vanishing of the two free contributions gives an
actual Boolean selection on the observation image, without first
assuming a soluble point of the family. -/
theorem residue_selects
    (h₀ : ∀ i : Fin q, rank P.D ≤ i.val → (U P.D *ᵥ (P.b + P.B *ᵥ P.v₀)) i = 0)
    (hN : ∀ t ∈ P.N, ∀ i : Fin q, rank P.D ≤ i.val → ((U P.D * P.B) *ᵥ t) i = 0) :
    Selects (fun v : P.F => P.residueRows.observe Finset.univ v.val)
      (fun v => P.E.Decision v.val) :=
  ⟨fun y => P.residueAnswer y.val, P.residueAnswer_valid ((free_zero_iff _ _).mpr h₀)
    (fun t ht => (free_B_iff _ _ t).mpr (hN t ht))⟩

end SHIGURE.Correction.Integral.Data

namespace SHIGURE.Correction.Effective.Data

open Smith IntegerAffineRepair.Obstruction
open scoped Matrix

/-- For an input lattice with generators, the decision scan of Theorem
21.25 certifies the compiled residue menu using only free directions. -/
theorem residueRows_decisionFailure {n p q k : ℕ} (P : Data ℤ n p q k)
    (hN : ∀ t ∈ P.N, free P.D (P.B *ᵥ t) = 0) :
    P.decisionFailure integerStrategy P.integral.residueRows Finset.univ = none :=
  (P.decisionFailure_iff_observe _ _).mpr (P.integral.residue_image hN)

end SHIGURE.Correction.Effective.Data
