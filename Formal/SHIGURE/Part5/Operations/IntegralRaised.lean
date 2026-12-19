import Formal.SHIGURE.Part5.Operations.IntegralComponents
import Formal.SHIGURE.Part5.Operations.ReadMap
import Mathlib.Data.Finite.Sigma
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# 構成16.28　実際の操作の整数複体の基底

## Implementation notes

構成16.12 の比較 `F` の始域に合わせ、セルと関係成分の対を添字とする積基底を
`ULift.moduleEquiv` で移す。同じラベルの異なる関係成分を区別するため、ここでは
ラベルで添字付けしない。算術判定に渡す段階でのみ、有限な添字を `Fin` に振り直す。
-/

open Module
open scoped Classical
universe u v w z
noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T) (R : L × S → L × S → Prop)

/-- 構成16.28 の関係成分基底を各セルに置く。有限性は定義16.1 の頂点・辺から得る。 -/
def raisedCellBasis (I : Type z) [Finite I] :
    Basis (Σ _ : I, Quot R) ℤ (ULift.{v} (I → Moves R)) := by
  letI := Fintype.ofFinite I
  exact (Pi.basis fun _ : I => componentBasis R).map ULift.moduleEquiv.symm

/-- 構成16.28 の積基底の代表元は、構成16.12 の原始操作を指定セル一つに置く。 -/
theorem raisedCellBasis_mk {I : Type z} [Finite I] (i : I) (p : L × S) :
    raisedCellBasis.{u,v,z} R I ⟨i, Quot.mk R p⟩ = ULift.up (Pi.single i (step R p)) := by
  letI := Fintype.ofFinite I
  rw [raisedCellBasis, Basis.map_apply, Pi.basis_apply, componentBasis_mk]
  rfl

/-- 構成16.28 の整数比較の始域の全次数の基底。定義16.1 の `P` に含まれる
Source と式の有限性から、構成16.12 の任意の関係の成分が有限となる。 -/
def raisedBases :
    ∀ k : ℤ, Σ d : ℕ, Basis (Fin d) ℤ ((Three.complex (raised.{u,v,z} K R)).X k)
  | 0 => by
    letI := P.sources
    letI := P.labels
    exact ⟨_, (raisedCellBasis.{u,v,z} R K.V).reindex (Finite.equivFin _)⟩
  | 1 => by
    letI := P.sources
    letI := P.labels
    exact ⟨_, (raisedCellBasis.{u,v,z} R K.E).reindex (Finite.equivFin _)⟩
  | 2 => ⟨0, Basis.empty PUnit.{max u v z + 1}⟩
  | .ofNat (k+3) => by
    haveI := ModuleCat.isZero_iff_subsingleton.mp
      (Three.isZero_X (raised.{u,v,z} K R) ((k+3 : ℕ) : ℤ) (by omega) (by omega) (by omega))
    exact ⟨0, Basis.empty _⟩
  | .negSucc k => by
    haveI := ModuleCat.isZero_iff_subsingleton.mp
      (Three.isZero_X (raised.{u,v,z} K R) (.negSucc k) (by omega) (by omega) (by omega))
    exact ⟨0, Basis.empty _⟩

include P in
/-- 構成16.28 の整数比較の始域は各次数で有限自由。定義16.1 の入力から
`raisedBases` が基底を与えるので、関係完全性を仮定する必要はない。 -/
theorem raised_finite_free (k : ℤ) :
    Module.Finite ℤ ((Three.complex (raised.{u,v,z} K R)).X k) ∧
    Module.Free ℤ ((Three.complex (raised.{u,v,z} K R)).X k) :=
  ⟨Module.Finite.of_basis (raisedBases P R k).2, Module.Free.of_basis (raisedBases P R k).2⟩

end SHIGURE.Diagnostic.Operation
