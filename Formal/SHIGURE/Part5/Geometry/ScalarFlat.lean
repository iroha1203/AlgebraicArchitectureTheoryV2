import Formal.SHIGURE.Part5.Diagnostics.LawFamily
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.RingHom.Flat

/-!
# 第16章 §16.4　固定したラベルに対する平坦な診断係数変更

## Implementation notes

定義16.1 の入力をそのまま使い、次数ごとに `ModuleCat.extendScalars` を適用する。
この関手は可換環上で係数を左側に置くテンソル積を用いる。診断加群の宇宙には
読み出しの値域とセルの宇宙が入るため、係数環と加群の宇宙が一致する場合の
`ModuleCat.preservesFiniteLimits_extendScalars_of_flat` の代わりに、
`Module.Flat.lTensor_exact` を短複体に適用する。
-/

open CategoryTheory
noncomputable section
universe u v w z r t
namespace SHIGURE.Diagnostic.Input

variable {Λ Γ : Type r} [CommRing Λ] [CommRing Γ] {f : Λ →+* Γ}

/-- §16.4 の係数変更に用いる補題。係数環の間の任意の射についてテンソル積は加法を保つ。 -/
scoped instance extendScalars_additive (f : Λ →+* Γ) :
    (ModuleCat.extendScalars.{_, _, t} f).Additive where
  map_add := by
    intro M N g h
    letI := f.toAlgebra
    exact ModuleCat.hom_ext (LinearMap.baseChange_add (A := Γ) g.hom h.hom)

/-- §16.4 の平坦性から短複体の完全性の保存を経てコホモロジーの保存を得る補題。 -/
theorem extendScalars_preservesHomology (hf : f.Flat) :
    (ModuleCat.extendScalars.{_, _, t} f).PreservesHomology := by
  apply ((Functor.exact_tfae (ModuleCat.extendScalars.{_, _, t} f)).out 1 2).mp
  intro C hC
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hC ⊢
  letI := f.toAlgebra
  letI : Module.Flat Λ Γ := hf
  exact Module.Flat.lTensor_exact Γ (f := C.f.hom) (g := C.g.hom) hC

variable {S L : Type u} {W : L → Type v} {T : Type w} {K : Cells.{z}}
  {D : ReadingData S L W} (P : Input D K T)

/-- 定理16.9 に伴う §16.4 の係数変更同型。定義16.1 のラベルと支持を固定し、
係数環の射の平坦性だけを仮定する。 -/
def flatHomologyIso (hf : f.Flat) (n : ℤ) :
    (ModuleCat.extendScalars f).obj (P.H Λ n) ≅
    (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (P.complex Λ)).homology n := by
  letI := extendScalars_preservesHomology.{r, max u v z r} hf
  exact (((P.complex Λ).sc n).mapHomologyIso (ModuleCat.extendScalars f)).symm

/-- §16.4 の同型を本文の順のテンソル積で表す。平坦な係数変更の後で
係数を制限し、`flatHomologyIso` にテンソル積の対称性を合成する。 -/
def flatHomologyEquiv (hf : f.Flat) (n : ℤ) :
    letI := f.toAlgebra
    TensorProduct Λ (P.H Λ n) Γ ≃ₗ[Λ]
      (ModuleCat.restrictScalars f).obj
        ((((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (P.complex Λ)).homology n) := by
  letI := f.toAlgebra
  exact (TensorProduct.comm Λ (P.H Λ n) Γ).trans
    ((ModuleCat.restrictScalars f).mapIso (P.flatHomologyIso hf n)).toLinearEquiv

/-- §16.4 の係数変更同型は定義16.1 の複体間の任意の比較射に対して自然である。
補題の仮定は平坦性と比較射だけである。 -/
theorem flatHomologyIso_naturality (hf : f.Flat) (n : ℤ)
    {S' L' : Type u} {W' : L' → Type v} {T' : Type*}
    {D' : ReadingData S' L' W'} {K' : Cells.{z}} {Q : Input D' K' T'}
    (g : P.complex Λ ⟶ Q.complex Λ) :
    (ModuleCat.extendScalars f).map (HomologicalComplex.homologyMap g n) ≫
      (Q.flatHomologyIso hf n).hom =
      (P.flatHomologyIso hf n).hom ≫ HomologicalComplex.homologyMap
        (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map g) n := by
  letI := extendScalars_preservesHomology.{r, max u v z r} hf
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map g) (ModuleCat.extendScalars f)

end SHIGURE.Diagnostic.Input
