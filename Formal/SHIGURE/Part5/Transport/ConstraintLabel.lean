import Formal.SHIGURE.Part5.Transport.ConstraintBasis

/-!
# 構成14.10c　行列比較の台と係数変更

## Implementation notes

構造保存式を課す前の全ての翻訳同型と比較行列を取る。
積では後の比較の行列を前の翻訳の sort で読み直す。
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
variable (D : Input k)

/-- 生記録の比較の翻訳成分と全頂点の行列成分。 -/
@[ext] structure Label (D : Input k) (R : Type u) [CommRing R] (i j : D.Index) where
  /-- 元の添字亜群における比較。 -/
  arrow : i ⟶ j
  /-- 頂点・sort ごとの可逆行列。 -/
  basis : Basis D R i

namespace Label
variable {D} {i j l m : D.Index}

/-- 同じ翻訳で行列を変えない比較。 -/
def identity (D : Input k) (R : Type u) [CommRing R] (i : D.Index) : Label D R i i :=
  ⟨𝟙 i,1⟩

/-- 理論同型に沿う階数の同定を用いた行列積。 -/
def trans (f : Label D R i j) (g : Label D R j l) : Label D R i l :=
  ⟨f.arrow ≫ g.arrow,pullBasis D f.arrow g.basis * f.basis⟩

/-- 逆の翻訳で読み直した逆行列。 -/
def symm (f : Label D R i j) : Label D R j i :=
  ⟨inv f.arrow,(pullBasis D (inv f.arrow) f.basis)⁻¹⟩

/-- 行列の左単位。 -/
theorem identity_trans (f : Label D R i j) : (identity D R i).trans f = f := by
  apply Label.ext
  · exact Category.id_comp _
  · change pullBasis D (𝟙 i) f.basis * 1 = _
    rw [pullBasis_id, mul_one]

/-- 行列の右単位。 -/
theorem trans_identity (f : Label D R i j) : f.trans (identity D R j) = f := by
  apply Label.ext
  · exact Category.comp_id _
  · change pullBasis D f.arrow (1 : Basis D R j) * f.basis = _
    rw [pullBasis_one, one_mul]

/-- 三つの比較の行列積の結合性。 -/
theorem trans_assoc (f : Label D R i j) (g : Label D R j l) (h : Label D R l m) :
    (f.trans g).trans h = f.trans (g.trans h) := by
  apply Label.ext
  · exact Category.assoc _ _ _
  · simp only [trans, pullBasis_comp, pullBasis_mul, mul_assoc]

/-- 逆比較から元の比較への合成。 -/
theorem symm_trans (f : Label D R i j) : f.symm.trans f = identity D R j := by
  apply Label.ext
  · exact IsIso.inv_hom_id _
  · exact mul_inv_cancel _

/-- 元の比較から逆比較への合成。 -/
theorem trans_symm (f : Label D R i j) : f.trans f.symm = identity D R i := by
  have e : f.symm.symm = f := by
    calc
      f.symm.symm = f.symm.symm.trans (identity D R j) := (trans_identity _).symm
      _ = f.symm.symm.trans (f.symm.trans f) := by rw [symm_trans]
      _ = f := by rw [← trans_assoc, symm_trans, identity_trans]
  have h := symm_trans f.symm
  rw [e] at h
  exact h

/-- 翻訳を保ち、各行列の全成分を移す。 -/
def map (b : R →+* S) (f : Label D R i j) : Label D S i j :=
  ⟨f.arrow,mapBasis D b f.basis⟩

/-- 係数変更は恒等比較を保つ。 -/
theorem map_identity (b : R →+* S) (i : D.Index) :
    map b (identity D R i) = identity D S i := by
  apply Label.ext
  · rfl
  exact mapBasis_one D b

/-- 係数変更は翻訳の異なる比較の合成を保つ。 -/
theorem map_trans (b : R →+* S) (f : Label D R i j) (g : Label D R j l) :
    map b (f.trans g) = (map b f).trans (map b g) := by
  apply Label.ext
  · rfl
  simp only [map, trans, mapBasis_mul, mapBasis_pull]

end Label
end SHIGURE.Transport.Constraint
