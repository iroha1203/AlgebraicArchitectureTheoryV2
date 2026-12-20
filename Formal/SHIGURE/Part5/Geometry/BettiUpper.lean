import Formal.SHIGURE.Part5.Geometry.BettiCompute
import Formal.SHIGURE.Part5.Diagnostics.DefectFinite

/-!
# 補題D.4　擬連接複体の一次 Betti 数の上半連続性

## Implementation notes

各点では局所代表から導来ファイバーのコホモロジーの有限次元性を確かめる。
近傍に共通の三項の基底を選び、次元が指定値を下回る点の開集合を元のスキームに
写す。局所代表を大域的に貼り合わせる必要はない。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}}
attribute [local instance] HasDerivedCategory.standard
open scoped SHIGURE.Diagnostic.Input
variable {E : CochainComplex X.Modules ℤ} (h : PseudoCoherent E)

/-- 補題D.4 の導来ファイバーの各次数の有限次元性。任意の点の近傍上の
上に有界な有限自由表示で計算する。 -/
theorem finite_derivedFiber (x : X) (n : ℤ) :
    FiniteDimensional (X.residueField x) ((derivedFiber h x).homology n) := by
  obtain ⟨U, hx, P, b, hb, hP, ⟨e⟩⟩ := h x
  let y : U.toScheme := ⟨x, hx⟩
  let D := localModel U.ι y P
  haveI : D.IsKProjective := isKProjective_localModel U.ι y P b hb hP
  let j := ((fiberComparison h x D (stalkDerivedIso E U y P e)).toHomologyIso n).toLinearEquiv
  obtain ⟨m, ⟨a⟩⟩ := hP n
  let v : Module.Basis (Fin m) (X.presheaf.stalk x) (D.X n) :=
    transportBasis (U.ι.stalkMap y) (stalkBasis y a)
  haveI := Input.finite_homology (X.residueField x)
    (A := ((ModuleCat.extendScalars (X.residue x).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj D) n (Module.Finite.of_basis (tensorBasis (X.residue x).hom v))
  exact Module.Finite.of_surjective j.symm.toLinearMap j.symm.surjective

/-- 補題D.4 の主張。任意のスキームで、擬連接複体の剰余体への導来ファイバーの
一次コホモロジー次元は上半連続である。 -/
theorem upperSemicontinuous_betti : UpperSemicontinuous (betti h) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨U, hxU, P, d, hd, hP, ⟨e⟩⟩ := h x
  obtain ⟨n, ⟨a⟩⟩ := hP 0
  obtain ⟨m, ⟨b⟩⟩ := hP 1
  obtain ⟨l, ⟨c⟩⟩ := hP 2
  have hs : UpperSemicontinuous (fun y : U.toScheme => betti h (U.ι y)) := by
    simp_rw [betti_onOpen h U P d hd hP e a b c]
    exact upperSemicontinuous_value U.toScheme _ _
  let S := (fun y : U.toScheme => betti h (U.ι y)) ⁻¹' Set.Iio r
  have ho : IsOpen S := upperSemicontinuous_iff_isOpen_preimage.mp hs r
  refine ⟨U.ι '' S, ?_, U.ι.isOpenEmbedding.isOpenMap _ ho, ⟨⟨x, hxU⟩, hx, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy

end SHIGURE.Diagnostic.Betti
