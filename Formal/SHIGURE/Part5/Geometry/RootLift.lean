import Formal.SHIGURE.Part5.Geometry.RootEtale
import Formal.SHIGURE.Part5.Geometry.RootTensor

/-!
# 補題D.6　根代数の冪等元を持ち上げるエタール近傍

## Implementation notes

元のモニック多項式の冪基底でパラメータ環を固定し、恒等射が表す冪等元を
普遍元として用いる。係数変更先で基底を取り直すと、異なる近傍における冪等元の
比較に基底間の変換が必要になる。`tensorEquiv` を使えば同じ普遍元から
`AdjoinRoot.map` で指定した冪等元を復元できる。
-/

open Polynomial
noncomputable section
namespace SHIGURE.FiniteRoot

variable {A : Type*} [CommRing A] {P : A[X]} (h : P.Monic)
  {B C : Type*} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- 補題D.6 の係数変更後の根代数の冪等元を分類する同値。
本文のモニック性から元の根代数の有限基底を得る。 -/
def rootIdempotents (B : Type*) [CommRing B] [Algebra A B] :
    (Parameter (AdjoinRoot.powerBasis' h).basis →ₐ[A] B) ≃
      {x : AdjoinRoot (P.map (algebraMap A B)) // IsIdempotentElem x} :=
  (idempotents (AdjoinRoot.powerBasis' h).basis B).trans
    ((tensorEquiv P B).toEquiv.subtypeEquiv (by
      intro x
      change IsIdempotentElem x ↔ IsIdempotentElem (tensorEquiv P B x)
      rw [IsIdempotentElem, IsIdempotentElem, ← map_mul, (tensorEquiv P B).injective.eq_iff]))

/-- 補題D.6 の `rootIdempotents` が表す冪等元を商代数で読む API。
係数変更は `tensorEquiv` で行う。 -/
theorem rootIdempotents_apply (f : Parameter (AdjoinRoot.powerBasis' h).basis →ₐ[A] B) :
    (rootIdempotents h B f).val =
      tensorEquiv P B (idempotents (AdjoinRoot.powerBasis' h).basis B f).val := rfl

/-- 補題D.6 の冪等元の分類は、係数変更の間の任意の射に対して自然である。 -/
theorem rootIdempotents_comp (f : Parameter (AdjoinRoot.powerBasis' h).basis →ₐ[A] B)
    (g : B →ₐ[A] C) :
    (rootIdempotents h C (g.comp f)).val =
      AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) (rootIdempotents h B f).val := by
  rw [rootIdempotents_apply, rootIdempotents_apply, idempotents_comp, tensorEquiv_map]

/-- 補題D.6 の指定された冪等元を通るエタール近傍。
本文のモニック性から得た冪基底のパラメータ環は `etale_parameter` によりエタールであり、
指定された冪等元を分類する射に沿って普遍元を写すと元の冪等元になる。
幾何点の係数体を含む任意の係数変更について成立する。 -/
theorem exists_etale_lift (e : AdjoinRoot (P.map (algebraMap A B))) (he : IsIdempotentElem e) :
    let D := Parameter (AdjoinRoot.powerBasis' h).basis
    Algebra.Etale A D ∧
      ∃ (f : D →ₐ[A] B) (x : AdjoinRoot (P.map (algebraMap A D))),
        IsIdempotentElem x ∧ AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f) x = e := by
  let D := Parameter (AdjoinRoot.powerBasis' h).basis
  let f := (rootIdempotents h B).symm ⟨e, he⟩
  let x := rootIdempotents h D (AlgHom.id A D)
  refine ⟨etale_parameter _, f, x.val, x.property, ?_⟩
  rw [show x = rootIdempotents h D (AlgHom.id A D) from rfl, ← rootIdempotents_comp,
    AlgHom.comp_id]
  exact congrArg Subtype.val ((rootIdempotents h B).apply_symm_apply ⟨e, he⟩)

end SHIGURE.FiniteRoot
