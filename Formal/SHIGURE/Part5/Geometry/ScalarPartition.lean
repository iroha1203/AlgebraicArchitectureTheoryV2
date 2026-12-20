import Formal.SHIGURE.Part5.Geometry.ScalarInput
import Formal.SHIGURE.Part5.Diagnostics.CellMapReindex
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# 定理16.9　同値分割上の診断複体とコホモロジー次元

## Implementation notes

異なる幾何点の値域全体を同一視する必要はない。読み出しごとに実現した値を、
それを与える同じ Source で対応させる。定義16.1 の可視セル系はその値の逆像だけで
決まるので、三次数の座標を同じラベル同値で並べ替えれば二つの微分も保たれる。
この方法では支持が空でも、全ての値が一つに合流しても同じ構成が使える。
-/

open CategoryTheory
universe u v z r
noncomputable section
namespace SHIGURE.Diagnostic

namespace Family

variable {I J : Type u} (C : I → Cells.{z}) (Λ : Type r) [CommRing Λ] (e : J ≃ I)

/-- 定理16.9 で用いる定義16.1 の再添字付け。ラベル同値だけで三項の同型を作る。 -/
def reindexIso : complex C Λ ≅ complex (C ∘ e) Λ :=
  Three.functor.mapIso (ShortComplex.isoMk
    (S₁ := short C Λ) (S₂ := short (C ∘ e) Λ)
    (LinearEquiv.piCongrLeft' Λ (fun i => (C i).V → Λ) e.symm).toModuleIso
    (LinearEquiv.piCongrLeft' Λ (fun i => (C i).E → Λ) e.symm).toModuleIso
    (LinearEquiv.piCongrLeft' Λ (fun i => (C i).F → Λ) e.symm).toModuleIso
    rfl rfl)

/-- 定理16.9 のラベル同値に沿う写像は命題16.2 の座標制限に一致する。 -/
theorem reindexIso_hom : (reindexIso C Λ e).hom = reindex C Λ e :=
  Three.hom_ext rfl rfl rfl

end Family

namespace Scalar

variable {S L : Type u} {W W' : Type v} {K : Cells.{z}}
    (a : L → S → W) (b : L → S → W')
    (p : ∀ l x y, a l x = a l y ↔ b l x = b l y)

/-- 定理16.9 の固定分割から得る一つの読み出しの実現値の同値。
分割の両方向を代表元による写像の全射性と単射性に使う。 -/
private def valueEquiv (l : L) : Set.range (a l) ≃ Set.range (b l) := by
  let f := fun w : Set.range (a l) => Set.rangeFactorization (b l) w.property.choose
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (x.property.choose_spec.symm.trans
      (((p l _ _).mpr (congrArg Subtype.val h)).trans y.property.choose_spec))
  · intro w
    obtain ⟨s, rfl⟩ := Set.rangeFactorization_surjective w
    exact ⟨Set.rangeFactorization (a l) s,
      Subtype.ext ((p l _ s).mp (Set.rangeFactorization (a l) s).property.choose_spec)⟩

/-- 定理16.9 の分割を固定すると、定義16.1 の式の添字を保つラベル同値が得られる。 -/
def labelEquiv : Label (data a).value ≃ Label (data b).value :=
  Equiv.sigmaCongrRight (valueEquiv a b p)

/-- 定理16.9 のラベル同値の計算規則。同じ Source の値を対応させる。 -/
theorem labelEquiv_apply (l : L) (s : S) :
    labelEquiv a b p ⟨l, Set.rangeFactorization (a l) s⟩ =
      ⟨l, Set.rangeFactorization (b l) s⟩ := by
  apply congrArg (Sigma.mk l)
  exact Subtype.ext ((p l _ s).mp (Set.rangeFactorization (a l) s).property.choose_spec)

variable [Finite S] [Finite L] (U : Support K S) (h : U.FaceMono)

/-- 定理16.9 の同値分割と構成16.8 の固定支持から、各ラベルの可視セル系が一致する。 -/
theorem visible_labelEquiv (i : Label (data a).value) :
    (input b U h).visible (labelEquiv a b p i) = (input a U h).visible i := by
  obtain ⟨l, w⟩ := i
  change Set.range (a l) at w
  obtain ⟨s, rfl⟩ := Set.rangeFactorization_surjective w
  rw [labelEquiv_apply]
  apply congrArg (U.visible h)
  refine (preimage_labelSet _ _ _ (input b U h).sufficient _).trans
    (Eq.trans ?_ (preimage_labelSet _ _ _ (input a U h).sufficient _).symm)
  exact Set.ext fun t => (p l t s).symm

/-- 定理16.9 の分割一定性を複体の段階で示す。構成16.8 の有限性・支持の包含と
各式での分割の一致を用い、診断係数は定義16.1 の任意の可換環に取る。 -/
def partitionIso (Λ : Type r) [CommRing Λ] :
    (input a U h).complex Λ ≅ (input b U h).complex Λ :=
  eqToIso (congrArg (fun C => Family.complex C Λ)
    (funext (visible_labelEquiv a b p U h)).symm) ≪≫
      (Family.reindexIso (input b U h).visible Λ (labelEquiv a b p)).symm

/-- 定理16.9 の固定分割上で、逆写像を命題16.2 の座標制限と可視セル系の一致で計算する。 -/
theorem partitionIso_inv (Λ : Type r) [CommRing Λ] :
    (partitionIso a b p U h Λ).inv =
      Family.reindex (input b U h).visible Λ (labelEquiv a b p) ≫
        eqToHom (congrArg (fun C => Family.complex C Λ)
          (funext (visible_labelEquiv a b p U h))) := by
  rw [← Family.reindexIso_hom]
  rfl

include p in
/-- 定理16.9 末尾の体係数での一定次元性。構成16.8 の同じ有限入力と支持のもと、
各式の同値分割が一致する二つの評価で任意次数のコホモロジー次元が等しい。 -/
theorem finrank_eq_of_partition (Λ : Type r) [Field Λ] (n : ℤ) :
    Module.finrank Λ ((input a U h).H Λ n) = Module.finrank Λ ((input b U h).H Λ n) :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (partitionIso a b p U h Λ)).toLinearEquiv.finrank_eq

end Scalar
end SHIGURE.Diagnostic
