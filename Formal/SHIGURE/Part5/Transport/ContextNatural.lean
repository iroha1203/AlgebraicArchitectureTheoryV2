import Formal.SHIGURE.Part5.Transport.ContextChange

/-!
# 定理14.10　解族の擬自然性の比較

## Implementation notes

第8章の解族の底の射は二度の引き戻しによる関手である。
同定の計算式と記録への射影を介して原始比較を持ち上げる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v i k w u' v' i' k' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {B : Type b} [Category.{h} B]

variable {D : System.{b,h,u,v,i,k,w} B} {D' : System.{b,h,u',v',i',k',w'} B}

namespace Change

variable (c : Change D D') (t : D.Tests) (s : D'.Tests)
    (hs : ∀ {a b : B} (f : a ⟶ b),
      Formula.Respects (D.move t f).marked (t a) (t b) (D.E.map f))
    (ht : ∀ {a b : B} (f : a ⟶ b),
      Formula.Respects (D'.move s f).marked (s a) (s b) (D'.E.map f))
    (valid : ∀ a, (c.across t s a).Valid)
    (comm : ∀ {a b : B} (f : a ⟶ b), Route.Commutes (c.square t s f))

/-- 各底で定理14.10 の関手を適用する。 -/
abbrev applyAt (a : B) := (c.across t s a).run (valid a)

/-- 記録成分の自然同型を固定同定付きの解族へ持ち上げる。 -/
def natural {a b : B} (f : a ⟶ b) :
    (D.action t hs f) ⋙ c.applyAt t s valid b ≅
      c.applyAt t s valid a ⋙ (D'.action s ht f) := by
  refine Stage.liftIso (X := D.stage t a) (Y := D'.stage s b)
    (H := (D.action t hs f) ⋙ c.applyAt t s valid b)
    (G := c.applyAt t s valid a ⋙ (D'.action s ht f))
    ?_ ?_
  · exact Functor.isoWhiskerLeft (D.stage t a).forget (c.r.naturality f)
  · intro x
    have h := (comm f).mark x.fst.fst x.fst.iso
    rw [Route.thenDo_mark,Route.thenDo_mark] at h
    exact h

/-- 自然性比較を記録に射影したときの成分。 -/
theorem natural_fst {a b : B} (f : a ⟶ b) (x : (D.stage t a).Sol) :
    ((c.natural t s hs ht valid comm f).hom.app x).fst.fst =
      (c.r.naturality f).hom.app x.fst.fst := rfl

end Change
end SHIGURE.Transport.Solution
