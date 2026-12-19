import Formal.SHIGURE.Part5.Transport.ConstraintCoordinates
import Formal.SHIGURE.Part5.Transport.RestrictionRaw

/-!
# 構成14.10c　支持された原始式の宣言制限

## Implementation notes

第8章の保持座標への代入で原始式そのものを作る。係数環を選ぶ前に各翻訳で
変数の支持を検査するため、制限後に同値な評価を外部から指定する必要がない。
許容性に依存しない等式を先に示し、正規形と生記録の対応で比較関手に接続する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility

open Restriction MvPolynomial

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {D : Input k} {n : ℕ}

/-- 設定14.9(3) の原始式を定義8.5 の残差の検査前に読むための補助写像。 -/
def rawRead (q : Inputs D n) (x : Raw D R) (j : Fin n) : R :=
  aeval x.data.coordinates (q x.index j)

/-- 構成14.10c の正規形から取り出した全座標を使うと、既存の原始読み取りになる。 -/
theorem rawRead_normal (q : Inputs D n) (x : Record D R) :
    rawRead q ((normal D R).symm x).val = read D q x := rfl

variable (C : Plan D) (q : Inputs D n)
    (h : ∀ i j, (↑(q i j).vars : Set (D.spec i).Coordinate) ⊆
      retainedDiagramCoordinates (D.spec i) (C.atIndex i).names)

/-- 構成14.10c の固定座標と保持パラメータの式を、支持する宣言に制限する。 -/
def selectedInputs : Inputs (smaller C) n := fun i j =>
  let A := C.atIndex i
  selectedDiagramPolynomial (D.spec i) A.names A.trees A.closed (q i j) (h i j)

/-- 設定14.9(4) の原始値に対する補題。支持があれば全生記録で評価が一致する。 -/
theorem rawRead_select (x : Raw D R) :
    rawRead (selectedInputs C q h) (rawSelect C x) = rawRead q x := by
  let A := C.atIndex x.index
  exact funext fun j => selectedRawData_aeval _ A.names A.trees A.closed A.sorts
    A.totals A.quantities A.extra A.units x.data (q x.index j) (h x.index j)

/-- 設定14.9(4) の宣言制限。許容記録での原始値の制限写像は各成分の恒等写像。 -/
theorem read_select (x : Record D R) :
    read (smaller C) (selectedInputs C q h) ((Restriction.select C R).obj x) =
      read D q x := by
  rw [← rawRead_normal, normal_select, rawRead_select, rawRead_normal]

/-- 設定14.9(4) の原始値の正方形。制限した式の各成分を環射で運ぶ。 -/
theorem read_select_map (b : R →ₐ[k] S) (x : Record D R) :
    read (smaller C) (selectedInputs C q h)
      ((Restriction.select C S).obj ((send D b).obj x)) =
      values b.toRingHom (read D q x) :=
  (read_select C q h _).trans (funext (read_map D b q x))

end SHIGURE.Transport.Constraint.Compatibility
