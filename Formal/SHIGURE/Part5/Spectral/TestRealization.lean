import Formal.SHIGURE.Part5.Spectral.FrameUnary
import Formal.SHIGURE.Part2.Quotient.RealizationQuotientEquivalence

/-!
# 定理D.8・16.32　全試験対象上の原始式の因子

## Implementation notes

第6章の実現の圏では係数基底への射も対象の一部である。離散圏での等式を取り出し、
同じ係数射のもとでの実現の同型に帰着する。これにより商から選んだ実現の表示に依存しない。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open scoped Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ}
  {B T : Scheme.{u}} {s : sig.SortType} (t : Spectral.Unary k sig s s)

/-- 定理D.8 の全実現の圏の対象から、係数射を固定した実現を取り出す。 -/
abbrev unpack (A : allSchemeRealizations P rank B) : SchemeRealization P rank A.obj.1.as :=
  ⟨A.obj.2, A.property⟩

/-- 定理D.8 の第6章の全実現の同型に対する一因子の不変性。 -/
theorem factor_eq {A D : allSchemeRealizations P rank B} (i : A ≅ D) :
    t.factor (unpack A) = t.factor (unpack D) := by
  obtain ⟨⟨⟨b⟩, E⟩, hE⟩ := A
  obtain ⟨⟨⟨c⟩, F⟩, hF⟩ := D
  have e : b = c := Discrete.eq_of_hom i.hom.hom.1
  subst c
  apply t.factor_iso
  exact ObjectProperty.isoMk _ ((CategoryTheory.Prod.snd _ _).mapIso
    ((ObjectProperty.ι _).mapIso i))

/-- 定理D.8 の実現の全試験における係数の引き戻し則。 -/
theorem factor_pullback (f : T ⟶ B) (A : allSchemeRealizations P rank B)
    {D : allSchemeRealizations P rank T}
    (i : D ≅ (allSchemeRealizationPullback P rank f).obj A) :
    (t.factor (unpack A)).map f.appTop.hom = t.factor (unpack D) := by
  rw [factor_eq t i]
  exact t.factor_map (unpack A) f (Iso.refl _)

end SHIGURE.Diagnostic.Tests
