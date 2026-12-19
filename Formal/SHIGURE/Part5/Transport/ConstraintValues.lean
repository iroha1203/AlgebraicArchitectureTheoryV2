import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramCoefficientTransport

/-!
# 構成14.10c　多項式組と値条件

## Implementation notes

等式には零の保存を、単元条件には逆元の像を使う。係数環に体や整域を仮定しない。
各検査を個別に扱うので、空の連言と任意個の連言が同じ構成に入る。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]

open MvPolynomial

variable {m n : ℕ}

/-- 有限座標への環射の作用。 -/
def values (b : R →+* S) (x : Fin m → R) : Fin m → S := fun i => b (x i)

/-- 基礎環上の有限多項式組を与えられた座標で評価する。 -/
def evaluate [Algebra k R] (p : Fin m → MvPolynomial (Fin n) k) (x : Fin n → R) :
    Fin m → R := fun i => aeval x (p i)

/-- 多項式組全体に対する原始演算の可換式。 -/
theorem evaluate_map [Algebra k R] [Algebra k S] (b : R →ₐ[k] S)
    (p : Fin m → MvPolynomial (Fin n) k) (x : Fin n → R) :
    evaluate p (values b.toRingHom x) = values b.toRingHom (evaluate p x) :=
  funext fun i => (comp_aeval_apply x b (p i)).symm

/-- 構成14.10c の値条件の方程式と単元の指定。 -/
structure Region (k : Type u) [CommRing k] (m : ℕ) where
  /-- 零と比較する出力の多項式。 -/
  zero : Set (MvPolynomial (Fin m) k)
  /-- 単元を要求する出力の多項式。 -/
  unit : Set (MvPolynomial (Fin m) k)

/-- 各係数代数での条件の解。 -/
def Region.locus (V : Region k m) (R : Type u) [CommRing R] [Algebra k R] :
    Set (Fin m → R) :=
  {x | (∀ p ∈ V.zero, aeval x p = 0) ∧ ∀ q ∈ V.unit, IsUnit (aeval x q)}

/-- 値条件を表す部分関手の係数作用。 -/
theorem Region.maps [Algebra k R] [Algebra k S] (V : Region k m) (b : R →ₐ[k] S) :
    Set.MapsTo (values b.toRingHom) (V.locus R) (V.locus S) := by
  intro x hx
  constructor
  · intro p hp
    exact (comp_aeval_apply x b p).symm.trans ((congrArg b (hx.1 p hp)).trans (map_zero b))
  · intro q hq
    change IsUnit (aeval (fun i => b (x i)) q)
    rw [← comp_aeval_apply]
    exact (hx.2 q hq).map b

/-- 連続する係数変更の成分作用。 -/
theorem values_comp (b : R →+* S) (c : S →+* U) (x : Fin m → R) :
    values c (values b x) = values (c.comp b) x := rfl

end SHIGURE.Transport.Constraint
