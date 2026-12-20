import Formal.SHIGURE.Part5.Geometry.BettiLocal
import Formal.SHIGURE.Part5.Geometry.BettiTransport
import Formal.SHIGURE.Part5.Geometry.BettiMatrix
import Formal.SHIGURE.Part5.Geometry.BettiRestrict
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

/-!
# 補題D.4　局所自由代表の茎の K 射影性

## Implementation notes

剰余体への導来テンソル積を計算するため、近傍上の複体の茎を
`restrictStalkIso` と同じスカラー制限で元の局所環上に移す。
一次コホモロジーに寄与する三項に先に切り詰めると、元の複体との
導来圏での同型が保たれるとは限らないため、全次数で茎を取る。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- 補題D.4 の局所代表 `P` の茎を像の点の局所環上で見る。
茎写像に沿うスカラー制限は任意のスキーム射で定義できる。 -/
abbrev localModel (x : X) (P : CochainComplex X.Modules ℤ) :
    CochainComplex (ModuleCat.{u} (Y.presheaf.stalk (f x))) ℤ :=
  ((moduleStalk x ⋙ ModuleCat.restrictScalars (f.stalkMap x).hom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P

/-- 補題D.4 の導来テンソル積の計算に使う `localModel` の API 補題。
開近傍の包含 `f` が茎の同型を与え、擬連接性が局所代表の上界 `hb` と
各項の有限自由表示 `hP` を与える。 -/
theorem isKProjective_localModel [IsOpenImmersion f] (x : X) (P : CochainComplex X.Modules ℤ)
    (b : ℤ) (hb : P.IsStrictlyLE b)
    (hP : ∀ i, ∃ n, Nonempty (P.X i ≅ standard X n)) :
    (localModel f x P).IsKProjective := by
  haveI : (localModel f x P).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact (moduleStalk x ⋙ ModuleCat.restrictScalars (f.stalkMap x).hom).map_isZero
      (P.isZero_of_isStrictlyLE b i hi)
  haveI (i : ℤ) : Projective ((localModel f x P).X i) := by
    obtain ⟨n, ⟨e⟩⟩ := hP i
    exact ModuleCat.projective_of_free (transportBasis (f.stalkMap x) (stalkBasis x e))
  exact CochainComplex.isKProjective_of_projective (localModel f x P) b

end SHIGURE.Diagnostic.Betti
