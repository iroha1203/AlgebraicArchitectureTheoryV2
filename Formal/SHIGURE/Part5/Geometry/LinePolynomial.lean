import Formal.SHIGURE.Part5.Geometry.LineAct

/-!
# 定理D.3　多項式からの原始式と Law

## Implementation notes

多項式を構文へ戻す際の項の一意性は不要である。各多項式について一つの項を
代入先に依存せずに取り、あらゆる係数変更後にも形式展開が指定通りであることを示す。
これにより一つの表示から第6章の Law と構成16.8 の読み出しをともに作れる。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {m : ℕ} {k R : Type u}

variable [CommRing k]

/-- 定理D.3 の多項式を表す原始式の存在。定義6.1 のすべての基底付き構造で
同じ式が指定した係数を持つ。 -/
theorem exists_term (p : MvPolynomial (Fin m) k) :
    ∃ t : Term k m, ∀ (R : Type u) [CommRing R] [Algebra k R]
      (M : TensorStructure R (signature m))
      (b : ∀ s, Module.Basis (Fin (rank m s)) R (M.carrier s)),
      t.expand (algebraMap k R) M b 0 = C (aeval (scalar M b) p) * X (coord m) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨.smul a (.var .here), ?_⟩
    intro R _ _ M b
    rw [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨.add t s, ?_⟩
    intro R _ _ M b
    rw [PolynomialTerm.expand, ht, hs, map_add, map_add, add_mul]
  | mul_X p i hp =>
    obtain ⟨t, ht⟩ := hp
    refine ⟨act i t, ?_⟩
    intro R _ _ M b
    rw [expand_act, ht, map_mul, aeval_X, mul_comm (aeval _ p), map_mul, mul_assoc]

/-- 定理D.3 の原始式。定数、加法、スカラー倍、単項演算の合成を使う。 -/
def term (p : MvPolynomial (Fin m) k) : Term k m := (exists_term p).choose

/-- 定理D.3 の原始式の係数は多項式の評価で与えられる。 -/
theorem expand_term (p : MvPolynomial (Fin m) k) [CommRing R] [Algebra k R]
    (M : TensorStructure R (signature m)) (b : ∀ s, Module.Basis (Fin (rank m s)) R (M.carrier s)) :
    (term p).expand (algebraMap k R) M b 0 = C (aeval (scalar M b) p) * X (coord m) :=
  (exists_term p).choose_spec R M b

/-- 定理D.3 の一つの多項式関係式に対応する Law。 -/
def law (p : MvPolynomial (Fin m) k) :
    PolynomialLaw k (signature m) [PUnit.unit] PUnit.unit :=
  ⟨term p, .zero _⟩

/-- 定理D.3 の有限個の関係式を第6章の生成元付き実現に入力する原始表示。 -/
def presentation {q : ℕ} (F : Fin q → MvPolynomial (Fin m) k) :
    AffineLawPresentation k (signature m) where
  tensorIndex := PEmpty
  tensorLaw := PEmpty.elim
  polynomialIndex := ULift.{u} (Fin q)
  inputs _ := [PUnit.unit]
  output _ := PUnit.unit
  polynomialLaw i := law (F i.down)

end SHIGURE.Diagnostic.Line
