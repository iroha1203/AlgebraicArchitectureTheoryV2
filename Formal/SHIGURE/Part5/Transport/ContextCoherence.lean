import Formal.SHIGURE.Part5.Transport.ContextNatural

/-!
# 定理14.10　単位と合成の整合

## Implementation notes

構成8.8 の二つの引き戻しで単位と合成の比較を記録に射影する。
記録成分の整合式は設定14.9(4) で与えたものが使え、同定と評価条件を
付けた後の整合式は射影の忠実性から従う。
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

/-- 記録と端点の原始可換式から得る条件付き解族の擬自然変換。 -/
def comparison : FamilyComparison (D.family t hs) (D'.family s ht) where
  app a := c.applyAt t s valid a
  naturality {a b} f :=
    NatIso.ofComponents (fun x => (c.natural t s hs ht valid comm f).app x)
      (fun g => by
        apply Stage.hom_ext (X := D'.stage s b)
        exact (c.r.naturality f).hom.naturality g.fst.fst)
  unit a x := by
    apply Stage.hom_ext (X := D'.stage s a)
    exact c.r.unit a x.fst.fst
  composition {_ _ d} f g x := by
    apply Stage.hom_ext (X := D'.stage s d)
    exact c.r.composition f g x.fst.fst

end Change
end SHIGURE.Transport.Solution
