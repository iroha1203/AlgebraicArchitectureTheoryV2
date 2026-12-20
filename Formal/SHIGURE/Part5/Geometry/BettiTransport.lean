import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 補題D.4　開近傍と元のスキームの局所環の間での基底の移送

## Implementation notes

開埋め込みの茎の射は元のスキームの局所環 `R` から近傍の局所環 `S` への同型である。
近傍で選んだ有限自由表示の基底を保つため、スカラー制限に `Module.Basis.mapCoeffs` を
使って座標だけを逆同型で戻す。独立に基底を選び直すと、微分の行列を比較する際に
基底変換が必要になる。
-/

open CategoryTheory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {R S : CommRingCat.{u}} (r : R ⟶ S) [IsIso r]
  {M N : ModuleCat.{u} S} {n m : ℕ}

/-- 補題D.4 の自由な項の茎の基底を元の局所環に移す。
`e` は近傍の有限自由表示から、`IsIso r` は開埋め込みの茎の同型から得る。 -/
def transportBasis (e : Module.Basis (Fin n) S M) :
    Module.Basis (Fin n) R ((ModuleCat.restrictScalars r.hom).obj M) :=
  letI := Module.compHom M r.hom
  e.mapCoeffs (asIso r).commRingCatIsoToRingEquiv.symm fun c x =>
    congrArg (fun a : S => a • x) ((asIso r).commRingCatIsoToRingEquiv.apply_symm_apply c)

/-- 補題D.4 の `transportBasis` の基底ベクトルは近傍で選んだものと一致する。
有限自由表示と開埋め込みに由来する同型を使う。 -/
theorem transportBasis_apply (e : Module.Basis (Fin n) S M) (i : Fin n) :
    transportBasis r e i = e i := by
  letI := Module.compHom M r.hom
  exact e.mapCoeffs_apply (asIso r).commRingCatIsoToRingEquiv.symm _ i

/-- 補題D.4 の `transportBasis` での微分の行列。近傍上の三項の隣り合う二項の
有限自由表示が `e`, `f` を与え、開埋め込みが茎の同型 `r` を与える。 -/
theorem transportBasis_matrix (e : Module.Basis (Fin n) S M) (f : Module.Basis (Fin m) S N)
    (d : M ⟶ N) :
    LinearMap.toMatrix (transportBasis r e) (transportBasis r f)
      ((ModuleCat.restrictScalars r.hom).map d).hom = (LinearMap.toMatrix e f d.hom).map (inv r).hom := by
  ext i j
  rw [LinearMap.toMatrix_apply, transportBasis_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  rfl

end SHIGURE.Diagnostic.Betti
