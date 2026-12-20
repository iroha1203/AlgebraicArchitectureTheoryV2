import Formal.SHIGURE.Part5.Numbering.NumberQuadratic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# 例D.10　根スキームの射影に対する étale 判定

## Implementation notes

例D.10 の二式を同じ基準で扱うため、根代数での導関数の可逆性を使う。
標準 étale 表示で導関数を可逆化しても、既に単元なら座標環は変わらない。
両表示の生成元を対応させる代数同型を作ると、局所化を経由せずに
`FiniteRoot.projection` 自身へ étale 性を移せる。
-/

open AlgebraicGeometry Polynomial

universe u
namespace SHIGURE.Diagnostic.Numbering

/-- 例D.10 の二つの根スキームを命題D.9 に渡すための補助補題。
係数環とモニック性は補題D.6 のアフィン表示に由来する。
`hd` は例D.10 の微分による判定条件で、各二次式の根の関係式から検証する。 -/
theorem etale_root_projection {A : Type u} [CommRing A] (P : A[X]) (hP : P.Monic)
    (hd : IsUnit (aeval (AdjoinRoot.root P) P.derivative)) :
    Etale (FiniteRoot.projection P) := by
  let D : StandardEtalePair A := ⟨P, hP, P.derivative, 1, 0, 1, by simp⟩
  have h : D.HasMap (AdjoinRoot.root P) :=
    ⟨(AdjoinRoot.aeval_eq P).trans AdjoinRoot.mk_self, hd⟩
  let e : D.Ring ≃ₐ[A] AdjoinRoot P :=
    AlgEquiv.ofAlgHom (D.lift _ h)
      (AdjoinRoot.liftAlgHom P (Algebra.ofId A D.Ring) D.X D.hasMap_X.1)
      (AdjoinRoot.algHom_ext (by simp)) (D.hom_ext (by simp))
  have ha : (AdjoinRoot.of P).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_equiv e)
  exact HasRingHomProperty.Spec_iff.mpr ha

end SHIGURE.Diagnostic.Numbering
