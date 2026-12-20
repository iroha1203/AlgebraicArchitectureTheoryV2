import Formal.SHIGURE.Part5.Geometry.CopyFamily
import Formal.SHIGURE.Part5.Geometry.ScalarDimension

/-!
# 定理D.3　直和の各コピーと読み出しの評価

## Implementation notes

直和全体の茎を先に計算し、得られた入力が評価後の読み出しの直和になることを確認する。
同じ点で各コピーについても定理16.9 を適用しておき、一次の直和表示で両者を使う。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Copies

variable {I : Type} [Finite I] {S : I → Type} [∀ i, Finite (S i)]
  {K : I → Cells.{0}} (U : ∀ i, Support (K i) (S i)) (h : ∀ i, (U i).FaceMono)
  {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (a : ∀ i, S i → A) (Λ : Type) [CommRing Λ] (x : Spec (.of Ω) ⟶ Spec (.of A))

open RootFamily

/-- 定理D.3 の各コピーで読み出しを同じ幾何点で評価する。 -/
abbrev eval (i : I) (s : S i) := ULift.up.{1} (atPoint x (a i s))

/-- 定理D.3 の直和全体の茎。 -/
abbrev fiber := scalarFiber (readings a) Λ (support U) (mono U h) x

/-- 定理D.3 の各コピーの茎。 -/
abbrev partFiber (i : I) := scalarFiber (fun _ : Unit => a i) Λ (U i) (h i) x

/-- 定理D.3 の直和全体の支持で計算した茎。式の値は同じコピーで評価した値である。 -/
def fiberIso : fiber U h a Λ x ≅ (diagram U h (eval a x)).complex Λ :=
  scalarFiberIso (readings a) Λ (support U) (mono U h) x

/-- 定理D.3 のコピーごとに定理16.9 を適用した同型。 -/
def partFiberIso (i : I) : partFiber U h a Λ x i ≅ (part U h (eval a x) i).complex Λ :=
  scalarFiberIso (fun _ : Unit => a i) Λ (U i) (h i) x

omit [Finite I] in
/-- 定理D.3 の体係数の場合の各コピーの一次の有限次元性。 -/
theorem finite_partFiber (k : Type) [Field k] (i : I) :
    FiniteDimensional k ((partFiber U h a k x i).homology 1) :=
  finiteDimensional_scalarFiber_homology (fun _ : Unit => a i) k (U i) (h i) x 1

end SHIGURE.Diagnostic.Copies
