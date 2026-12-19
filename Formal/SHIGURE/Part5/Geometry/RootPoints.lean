import Formal.SHIGURE.Part5.Geometry.RootPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# 補題D.1・D.6　幾何ファイバーの点と相異なる根

## Implementation notes

幾何点への係数変更後の多項式を `P` とする。根から点への写像を評価準同型の核で定めると、
閉埋込みによる点の像を、評価の合成から計算できる。局所 Artin 因子の番号付けを選ぶと
この比較に別途同定が必要になる。素イデアルで割った体の埋め込みは全射性の証明だけに使う。
-/

open Polynomial
noncomputable section
namespace SHIGURE.FiniteRoot
variable {Ω : Type*} [Field Ω] {P : Ω[X]}

/-- 補題D.6 の幾何ファイバーでの根の条件を、評価準同型の構成に渡す API。
係数変更済みなので係数写像は恒等写像である。 -/
theorem eval₂_eq_zero (a : values P (RingHom.id Ω)) :
    P.eval₂ (RingHom.id Ω) a.val = 0 := by
  rw [← eval_map]
  exact a.property

/-- 補題D.1・D.6 の根が定める幾何ファイバーの点。体への評価の核は素イデアルである。 -/
def point (a : values P (RingHom.id Ω)) : PrimeSpectrum (AdjoinRoot P) :=
  ⟨RingHom.ker (AdjoinRoot.lift (RingHom.id Ω) a.val (eval₂_eq_zero a)), RingHom.ker_isPrime _⟩

/-- 補題D.6 の制限の比較に使う `point` の所属条件。根で評価して零になる元を読む。 -/
theorem mem_point_iff (a : values P (RingHom.id Ω)) (x : AdjoinRoot P) :
    x ∈ (point a).asIdeal ↔ AdjoinRoot.lift (RingHom.id Ω) a.val (eval₂_eq_zero a) x = 0 :=
  RingHom.mem_ker

/-- 補題D.6 の相異なる根を区別する API。一次式の消滅だけで根を復元できる。 -/
theorem root_sub_mem_point_iff (a : values P (RingHom.id Ω)) (c : Ω) :
    AdjoinRoot.root P - AdjoinRoot.of P c ∈ (point a).asIdeal ↔ a.val = c := by
  simp [mem_point_iff, sub_eq_zero]

/-- 補題D.1・D.6 の根から点への写像は、体上ならば重根があっても単射である。 -/
theorem point_injective (P : Ω[X]) : Function.Injective (point (P := P)) := by
  intro a b h
  apply Subtype.ext
  rw [← root_sub_mem_point_iff, h, root_sub_mem_point_iff]

/-- 補題D.6 の幾何ファイバーの離散性。モニック性から有限次元となり Artin 環を得る。
次数零の空ファイバーを含む。 -/
theorem discreteTopology (h : P.Monic) : DiscreteTopology (PrimeSpectrum (AdjoinRoot P)) := by
  have := h.finite_adjoinRoot
  have := IsArtinianRing.of_finite Ω (AdjoinRoot P)
  infer_instance

variable [IsAlgClosed Ω]

/-- 補題D.6 の幾何ファイバーの各点は根で表せる。モニック性により剰余体は有限次拡大で、
幾何点の係数体が代数閉なのでその中に埋め込める。 -/
theorem point_surjective (h : P.Monic) : Function.Surjective (point (P := P)) := by
  intro p
  have := h.finite_adjoinRoot
  have := IsArtinianRing.of_finite Ω (AdjoinRoot P)
  letI := Ideal.Quotient.field p.asIdeal
  let e : (AdjoinRoot P ⧸ p.asIdeal) →ₐ[Ω] Ω := IsAlgClosed.lift
  let φ := e.comp (Ideal.Quotient.mkₐ Ω p.asIdeal)
  let a : values P (RingHom.id Ω) :=
    ⟨φ (AdjoinRoot.root P), by
      rw [mem_values, eval_map]
      exact AdjoinRoot.aeval_algHom_eq_zero P φ⟩
  have he : AdjoinRoot.lift (RingHom.id Ω) a.val (eval₂_eq_zero a) = φ.toRingHom :=
    congrArg AlgHom.toRingHom (AdjoinRoot.liftAlgHom_eq_algHom P φ)
  refine ⟨a, PrimeSpectrum.ext ?_⟩
  apply Ideal.ext
  intro x
  rw [mem_point_iff, he]
  change e (Ideal.Quotient.mk p.asIdeal x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- 補題D.1・D.6 の幾何ファイバーの点と相異なる根の同定。
幾何点の代数閉体とモニック性は本文の仮定で、分解や単根性は仮定しない。 -/
def pointsEquiv (h : P.Monic) :
    values P (RingHom.id Ω) ≃ PrimeSpectrum (AdjoinRoot P) :=
  Equiv.ofBijective point ⟨point_injective P, point_surjective h⟩

/-- 補題D.6 の同定の順方向を評価の核として計算する API。 -/
theorem pointsEquiv_apply (h : P.Monic) (a : values P (RingHom.id Ω)) :
    pointsEquiv h a = point a := rfl

end SHIGURE.FiniteRoot
