import Formal.SHIGURE.Part5.Spectral.InvariantOrbit

/-!
# 定理D.8・16.32　不変な読み出しの自明化上の値

## Implementation notes

第6章の fppf 局所自明化を正則 torsor との同型に移し、試験対象の射影の局所切断と
局所の読み出しを別々に取り出す。局所の値の定義に大域のフレームを仮定しない。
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

variable (Q : QuotientObject a T) (e : RightTorsor.Iso Q.torsor (regularRightTorsor G Q.base))

/-- 定理D.8 の正則 torsor への自明化から単位を引き戻して得る切断。 -/
def localUnit : T ⟶ Q.torsor.total.left :=
  ((MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G Q.base).X) ≫ e.iso.inv).left

/-- 定理D.8 の自明化から得る切断の射影は恒等射。 -/
theorem localUnit_hom : localUnit a Q e ≫ Q.torsor.total.hom = 𝟙 T :=
  ((MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G Q.base).X) ≫ e.iso.inv).w

include hi in
/-- 定理D.8 の局所の値を torsor に引き戻すと、同変射による読み出しに一致する。 -/
theorem local_value :
    Q.torsor.total.hom ≫ (trivializedQuotientPoint Q e).left ≫ h = Q.map.left ≫ h :=
  value_of_hom a h (trivializedQuotientIso Q e).inv _
    (regular_value a h hi (trivializedQuotientPoint Q e))

/-- 定理D.8 の局所自明化から元の torsor への射を得る。
試験スキームの被覆の各射に適用する。 -/
theorem local_lift {T' : Scheme.{u}} (f : T' ⟶ T)
    (i : RightTorsor.Iso (Q.baseChange f).torsor (regularRightTorsor G (f ≫ Q.base))) :
    (localUnit a (Q.baseChange f) i ≫ pullback.fst Q.torsor.total.hom f) ≫ Q.torsor.total.hom = f := by
  have w : localUnit a (Q.baseChange f) i ≫ pullback.snd Q.torsor.total.hom f = 𝟙 T' :=
    localUnit_hom a (Q.baseChange f) i
  rw [Category.assoc, pullback.condition, ← Category.assoc, w, Category.id_comp]

end SHIGURE.Diagnostic.Tests
