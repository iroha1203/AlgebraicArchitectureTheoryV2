import Formal.SHIGURE.Part5.Geometry.ScalarFlat
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# 第16章 §16.4　ラベルを固定した診断複体の係数変更

## Implementation notes

定義16.1 の各項はラベルごとに異なる可視セル上の関数の積である。
基底に番号を振るとセルの出現との対応を別途管理する必要があるため、
`TensorProduct.piRight` でラベルを、`TensorProduct.piScalarRight` で
各ラベルのセルをそのまま保つ。係数は `ModuleCat.extendScalars` に従い左に置く。
定理16.9 に伴う平坦係数変更では、この同型にコホモロジー関手を適用する。
-/

open CategoryTheory TensorProduct
open scoped ChangeOfRings
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic

variable {Λ Γ : Type r} [CommRing Λ] [CommRing Γ] (f : Λ →+* Γ)

namespace Scalar
open scoped SHIGURE.Diagnostic.Input

variable {I : Type u} [Finite I] (J : I → Type z) [∀ i, Finite (J i)]

/-- §16.4 の各項の同型。定義16.1 の有限ラベルと有限可視セルを添字に使う。 -/
private def coordinates :
    (ModuleCat.extendScalars f).obj (ModuleCat.of Λ (∀ i, J i → Λ)) ≅
      ModuleCat.of Γ (∀ i, J i → Γ) := by
  classical
  letI := f.toAlgebra
  letI := Fintype.ofFinite I
  letI (i : I) := Fintype.ofFinite (J i)
  exact LinearEquiv.toModuleIso
    (piRight Λ Γ Γ (fun i => J i → Λ) ≪≫ₗ
      LinearEquiv.piCongrRight fun i => piScalarRight Λ Γ Γ (J i))

/-- §16.4 の座標同型の計算。純テンソルの各座標に係数環の射を作用させる。 -/
private theorem coordinates_tmul (t : Γ) (x : ∀ i, J i → Λ) (i : I) (j : J i) :
    (coordinates f J).hom (t ⊗ₜ[Λ,f] x) i j = f (x i j) * t := by
  classical
  letI := f.toAlgebra
  letI := Fintype.ofFinite I
  letI (i : I) := Fintype.ofFinite (J i)
  change piScalarRight Λ Γ Γ (J i) (t ⊗ₜ[Λ] x i) j = _
  rw [piScalarRight_apply, piScalarRightHom_tmul]
  rfl

variable (A : I → Cells.{z})

/-- §16.4 の固定セル系における同型の各成分。三項以外は関手による零対象の保存を使う。 -/
private def degree : ∀ n : ℤ,
    (ModuleCat.extendScalars f).obj ((Family.complex A Λ).X n) ≅ (Family.complex A Γ).X n
  | 0 => coordinates f fun i => (A i).V
  | 1 => coordinates f fun i => (A i).E
  | 2 => coordinates f fun i => (A i).F
  | .ofNat (_n + 3) => (ModuleCat.extendScalars.{r, r, max u z r} f).mapZeroObject
  | .negSucc _n => (ModuleCat.extendScalars.{r, r, max u z r} f).mapZeroObject

/-- §16.4 の次数零の正方形。定義16.1 の端点差は係数環の射で保たれる。 -/
private theorem degree_zero :
    (degree f A 0).hom ≫ (Family.complex A Γ).d 0 1 =
      (ModuleCat.extendScalars f).map ((Family.complex A Λ).d 0 1) ≫ (degree f A 1).hom := by
  rw [Family.complex_d_zero, Family.complex_d_zero]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  funext i e
  change (A i).d0 Γ ((coordinates f (fun j => (A j).V)).hom ((1 : Γ) ⊗ₜ[Λ,f] x) i) e =
    (coordinates f (fun j => (A j).E)).hom ((1 : Γ) ⊗ₜ[Λ,f] Family.d0 A Λ x) i e
  rw [Cells.d0_apply, coordinates_tmul, coordinates_tmul, coordinates_tmul,
    Family.d0_apply, Cells.d0_apply, map_sub, sub_mul]

/-- §16.4 の次数一の正方形。定義16.1 の三辺の符号を順に保つ。 -/
private theorem degree_one :
    (degree f A 1).hom ≫ (Family.complex A Γ).d 1 2 =
      (ModuleCat.extendScalars f).map ((Family.complex A Λ).d 1 2) ≫ (degree f A 2).hom := by
  rw [Family.complex_d_one, Family.complex_d_one]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  funext i b
  change (A i).d1 Γ ((coordinates f (fun j => (A j).E)).hom ((1 : Γ) ⊗ₜ[Λ,f] x) i) b =
    (coordinates f (fun j => (A j).F)).hom ((1 : Γ) ⊗ₜ[Λ,f] Family.d1 A Λ x) i b
  rw [Cells.d1_apply, coordinates_tmul, coordinates_tmul, coordinates_tmul, coordinates_tmul,
    Family.d1_apply, Cells.d1_apply, map_add, map_sub, add_mul, sub_mul]

/-- §16.4 の隣接微分との整合。定義16.1 の三項以外は零対象の性質を使う。 -/
private theorem degree_comm : ∀ n : ℤ,
    (degree f A n).hom ≫ (Family.complex A Γ).d n (n+1) =
      (ModuleCat.extendScalars f).map ((Family.complex A Λ).d n (n+1)) ≫
        (degree f A (n+1)).hom
  | 0 => degree_zero f A
  | 1 => degree_one f A
  | .ofNat (_n + 2) => (Limits.isZero_zero _).eq_of_tgt _ _
  | .negSucc _n => ((ModuleCat.extendScalars.{r, r, max u z r} f).map_isZero
      (Limits.isZero_zero _)).eq_of_src _ _

end Scalar

namespace Input

variable {S L : Type u} {W : L → Type v} {T : Type w} {K : Cells.{z}}
  {D : ReadingData S L W}

/-- §16.4 の固定ラベルでの係数変更同型。定義16.1 の有限性は入力から得る。
任意の可換環の射に対し、各項に係数拡大を施した複体を新しい診断複体と同定する。 -/
def extendScalarsIso (P : Input D K T) (f : Λ →+* Γ) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (P.complex Λ) ≅ P.complex Γ := by
  letI := P.finite_labels
  refine HomologicalComplex.Hom.isoOfComponents (Scalar.degree f P.visible) ?_
  rintro i j (rfl : i + 1 = j)
  exact Scalar.degree_comm f P.visible i

variable (P : Input D K T)

/-- §16.4 の係数変更は定義16.1 の各頂点の座標に作用する。 -/
theorem extendScalarsIso_zero (f : Λ →+* Γ) (t : Γ) (x : Family.C0 P.visible Λ)
    (a) (v : (P.visible a).V) :
    (P.extendScalarsIso f).hom.f 0 (t ⊗ₜ[Λ,f] x) a v = f (x a v) * t := by
  letI := P.finite_labels
  exact Scalar.coordinates_tmul f (fun i => (P.visible i).V) t x a v

/-- §16.4 の係数変更は定義16.1 の各辺の座標に作用する。 -/
theorem extendScalarsIso_one (f : Λ →+* Γ) (t : Γ) (x : Family.C1 P.visible Λ)
    (a) (e : (P.visible a).E) :
    (P.extendScalarsIso f).hom.f 1 (t ⊗ₜ[Λ,f] x) a e = f (x a e) * t := by
  letI := P.finite_labels
  exact Scalar.coordinates_tmul f (fun i => (P.visible i).E) t x a e

/-- §16.4 の係数変更は定義16.1 の各面の座標に作用する。 -/
theorem extendScalarsIso_two (f : Λ →+* Γ) (t : Γ) (x : Family.C2 P.visible Λ)
    (a) (b : (P.visible a).F) :
    (P.extendScalarsIso f).hom.f 2 (t ⊗ₜ[Λ,f] x) a b = f (x a b) * t := by
  letI := P.finite_labels
  exact Scalar.coordinates_tmul f (fun i => (P.visible i).F) t x a b

/-- §16.4 の平坦係数変更による同型。平坦性を使う `flatHomologyIso` の後に、
固定ラベルでの複体同型から誘導される射を合成し、定義16.1 の診断コホモロジーに戻す。
射影補題では順射と逆射をそれぞれの合成に展開する。 -/
@[simps! hom inv]
def flatCoefficientsIso {f : Λ →+* Γ} (hf : f.Flat) (n : ℤ) :
    (ModuleCat.extendScalars f).obj (P.H Λ n) ≅ P.H Γ n :=
  P.flatHomologyIso hf n ≪≫ HomologicalComplex.homologyMapIso (P.extendScalarsIso f) n

end Input
end SHIGURE.Diagnostic
