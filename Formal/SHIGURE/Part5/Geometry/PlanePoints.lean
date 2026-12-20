import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# 命題D.5　直線の生成点と原点

## Implementation notes

二変数を有限添字で区別する。直線の生成点は第一変数の単項イデアル、
原点は両変数への零代入の核として定義し、イデアルの包含から特殊化を得る。
-/

open CategoryTheory AlgebraicGeometry MvPolynomial
noncomputable section
namespace SHIGURE.Diagnostic.Plane

/-- 命題D.5 の二変数多項式環。 -/
abbrev Coord := MvPolynomial (Fin 2) ℚ

/-- 命題D.5 の V(λ) の生成点。変数は素元である。 -/
def generic : PrimeSpectrum Coord :=
  ⟨Ideal.span {X 0}, (Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime⟩

/-- 命題D.5 の原点。 -/
def origin : PrimeSpectrum Coord :=
  ⟨RingHom.ker (eval (fun _ : Fin 2 => (0 : ℚ))), RingHom.ker_isPrime _⟩

/-- 命題D.5 の直線の生成点から原点への特殊化。 -/
theorem specializes : generic ⤳ origin := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  change Ideal.span {(X 0 : Coord)} ≤ RingHom.ker (eval (fun _ => (0 : ℚ)))
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  exact eval_X _

open Classical in
/-- 命題D.5 の二変数の零・非零条件からなる指示関数。 -/
def beta (x : PrimeSpectrum Coord) : ℕ :=
  if X 0 ∈ x.asIdeal ∧ X 1 ∉ x.asIdeal then 1 else 0

/-- 命題D.5 の生成点での値。第一変数は第二変数を割り切らない。 -/
theorem beta_generic : beta generic = 1 := by
  apply if_pos
  change (X 0 : Coord) ∈ Ideal.span {X 0} ∧ (X 1 : Coord) ∉ Ideal.span {X 0}
  simp [Ideal.mem_span_singleton]

/-- 命題D.5 の原点での値。第二変数も零になる。 -/
theorem beta_origin : beta origin = 0 := by
  apply if_neg
  intro h
  apply h.2
  exact RingHom.mem_ker.mpr (eval_X _)

end SHIGURE.Diagnostic.Plane
