import Formal.SHIGURE.Part5.Spectral.TestProduct

/-!
# 定理D.8・16.32　フレーム torsor からの多項式の復元

## Implementation notes

定理6.7 の単位は、商を経由して得る実現と元の実現の同型を与える。
試験対象の取り替えを許して、基底付き普遍実現の正則 torsor にも使えるようにする。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open scoped Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
  {L S : Type u} [Finite S] {r : L → S → sig.SortType}
  (t : ∀ l s, Spectral.Unary k sig (r l s) (r l s))
  {B : Scheme.{u}} {b : B ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)

/-- 定理D.8 の実現に付随する試験対象。滑らかさを仮定せず全試験の圏で考える。 -/
abbrev framed : All (basedAction P rank) :=
  ⟨B, quotientObjectOfRealization P rank E⟩

/-- 定理D.8 のフレーム torsor と同型な対象から、係数基底を含む実現を復元する。 -/
def recoverIso {Q : QuotientObject (basedAction P rank) B}
    (e : quotientObjectOfRealization P rank E ≅ Q) :
    (realizationFiberObject P rank E).of ≅ data P rank ⟨B, Q⟩ := by
  let F := ((quotientToRealization P rank).app (.mk (op B))).toFunctor
  let A := realizationFiberObject P rank E
  let j := ((realizationQuotientEquivalence P rank).unit.hom.as.app (.mk (op B))).toNatTrans.app A
  let i := realizationToQuotient_obj P rank E ≪≫ e
  exact j.iso ≪≫ (F.map i.hom).iso

omit [Finite sig.SortType] in
/-- 定理D.8 の全実現での同型に対する支持多項式の一致。 -/
theorem polynomial_of_iso {A D : allSchemeRealizations P rank B} (i : A ≅ D) :
    Spectral.polynomial t (unpack A) = Spectral.polynomial t (unpack D) :=
  congrArg RootFamily.product (funext fun l => funext fun s => factor_eq (t l s) i)

/-- 定理D.8 のフレーム torsor と同型な任意の商の試験対象での係数。 -/
theorem product_of_iso {Q : QuotientObject (basedAction P rank) B}
    (e : quotientObjectOfRealization P rank E ≅ Q) :
    product P rank t ⟨B, Q⟩ = Spectral.polynomial t E :=
  (polynomial_of_iso P rank t (recoverIso P rank E e)).symm

/-- 定理D.8 のフレーム torsor の試験対象では原始式の元の多項式に戻る。 -/
theorem product_framed : product P rank t (framed P rank E) = Spectral.polynomial t E :=
  product_of_iso P rank t E (Iso.refl _)

end SHIGURE.Diagnostic.Tests
