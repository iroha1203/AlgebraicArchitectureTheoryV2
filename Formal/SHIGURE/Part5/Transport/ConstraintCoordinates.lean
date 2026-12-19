import Formal.SHIGURE.Part5.Transport.ConstraintReading
import Formal.SHIGURE.Part5.Transport.ConstraintValues

/-!
# 構成14.10c　比較不変な原始読み取り

## Implementation notes

固定座標や保持パラメータを、翻訳ごとの座標環の元で指定する。
固定でない成分を読み取らないため、全ての行列比較に対する不変性を要求する。
係数変更後の各読み取りは多項式の評価から計算する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

open MvPolynomial

variable {n m : ℕ}

/-- 翻訳ごとの有限座標上の原始式。 -/
abbrev Inputs (n : ℕ) := (i : D.Index) → Fin n → MvPolynomial (D.spec i).Coordinate k

/-- 係数・行列・保持パラメータを含む座標配列で原始式を読む。 -/
def read (q : Inputs D n) (x : Record D R) (j : Fin n) : R :=
  let c : IndexedDiagramCandidate D.spec R := x
  aeval c.2.data.coordinates (q c.1 j)

/-- 構成14.10c の原始値の輸送式。 -/
theorem read_map (b : R →ₐ[k] S) (q : Inputs D n) (x : Record D R) (j : Fin n) :
    read D q ((change D b).onData none x) j = b (read D q x j) := by
  let c : IndexedDiagramCandidate D.spec R := x
  exact c.2.data.mapCoefficients_aeval b (q c.1 j)

/-- 設定14.9(3) で、比較が固定する原始式と、それらからの多項式評価。 -/
structure Observation (n m : ℕ) where
  /-- 各翻訳で固定データから読み取る原始式。 -/
  coordinates : Inputs D n
  /-- 中間座標だけに課す比較不変性。 -/
  fixed : ∀ {A : Type u} [CommRing A] [Algebra k A] {x y : Record D A},
    (x ⟶ y) → ∀ j, read D coordinates x j = read D coordinates y j
  /-- 原始式に施す有限演算。 -/
  output : Fin m → MvPolynomial (Fin n) k

/-- 読み取りと多項式評価を合成した値の係数変更。 -/
theorem output_map (b : R →ₐ[k] S) (o : Observation D n m) (x : Record D R) :
    evaluate o.output (read D o.coordinates ((change D b).onData none x)) =
      values b.toRingHom (evaluate o.output (read D o.coordinates x)) := by
  rw [show read D o.coordinates ((change D b).onData none x) =
    values b.toRingHom (read D o.coordinates x) from funext (read_map D b o.coordinates x)]
  exact evaluate_map b _ _

end SHIGURE.Transport.Constraint
