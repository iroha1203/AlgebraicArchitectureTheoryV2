import Formal.SHIGURE.Part5.Spectral.InvariantLocal
import Formal.SHIGURE.Part5.Spectral.InvariantPaste

/-!
# 定理D.8・16.32　固定値域への読み出しの降下

## Implementation notes

商の試験対象の torsor に fppf 局所切断を取り、値域のスキームへの射の降下を使う。
試験射に対する自然性も同じ貼り合わせの一意性から得るので、自明化を一斉に選ぶ必要はない。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
open CartesianMonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
  {Z T : Scheme.{u}} (h : X.left ⟶ Z)
  (hi : a.action.left ≫ h = (fst X G.X).left ≫ h)

include hi in
/-- 定理D.8 の不変な読み出しは、任意の同変 torsor の全空間から試験スキームへ一意に降りる。 -/
theorem existsUnique_value (Q : QuotientObject a T) :
    ∃! d : T ⟶ Z, Q.torsor.total.hom ≫ d = Q.map.left ≫ h := by
  obtain ⟨C, ht⟩ := Q.torsor.locallyTrivial
  let e i := localRegularTorsorIso Q (C.f i) (ht i).some
  let m i := (trivializedQuotientPoint (Q.baseChange (C.f i)) (e i)).left ≫ h
  let l i := localUnit a (Q.baseChange (C.f i)) (e i) ≫
    pullback.fst Q.torsor.total.hom (C.f i)
  refine paste_value _ _ C m l (fun i => local_lift a Q (C.f i) (e i)) ?_
  intro i
  rw [← Category.assoc]
  exact local_value a h hi _ (e i)

/-- 定理D.8 の固定値域への読み出しを全試験に降ろした値。 -/
def reading (Y : All a) : Y.base ⟶ Z :=
  (existsUnique_value a h hi (object a Y)).exists.choose

/-- 定理D.8 の降下した値は torsor 上で原始読み出しに戻る。 -/
theorem reading_spec (Y : All a) :
    (object a Y).torsor.total.hom ≫ reading a h hi Y = (object a Y).map.left ≫ h :=
  (existsUnique_value a h hi (object a Y)).exists.choose_spec

/-- 定理D.8 の全試験上での自然性。試験射の基底射に沿って読み出しの値を移す。 -/
theorem reading_natural {Y Y' : All a} (f : Y ⟶ Y') :
    f.base ≫ reading a h hi Y' = reading a h hi Y :=
  (existsUnique_value a h hi (object a Y)).unique
    (value_of_hom a h (show object a Y ⟶ (object a Y').baseChange f.base from f.fiber) _
      (value_baseChange a h _ _ (reading_spec a h hi Y') f.base)) (reading_spec a h hi Y)

/-- 定理D.8 の降下した値を標準アトラスへ戻すと元の読み出しを得る。 -/
theorem reading_atlas :
    reading a h hi ⟨X.left, regularQuotientObject a (𝟙 X)⟩ = h := by
  apply (existsUnique_value a h hi (regularQuotientObject a (𝟙 X))).unique
  · exact reading_spec a h hi _
  · simpa only [Over.id_left, Category.id_comp] using regular_value a h hi (𝟙 X)

end SHIGURE.Diagnostic.Tests
