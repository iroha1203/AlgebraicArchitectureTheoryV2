import Formal.SHIGURE.Part5.Transport.ContextValues
import Formal.SHIGURE.Part5.Transport.ContextCoherence

/-!
# 定理14.10　指定された原始読み取りからの擬自然変換

## Implementation notes

値写像の整合は各節から、端点と固定対象の整合は原始可換式から
取り出す。解族の対象や射についての自然性は仮定しない。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v i k w u' v' i' k' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {B : Type b} [Category.{h} B]

variable {D : System.{b,h,u,v,i,k,w} B} {D' : System.{b,h,u',v',i',k',w'} B}

namespace Change

variable (c : Change D D') (t : D.Tests) (s : D'.Tests)
    {tree : Formula.Values.{b,h,w,w'} B}
    (aligned : Formula.Aligned (X := D.Marked) (Y := D'.Marked)
      (E := D.E) (E' := D'.E) (fun f => (D.move t f).marked)
      (fun f => (D'.move s f).marked) (fun a => (c.across t s a).marked) t s c.j tree)
    (subset : ∀ a, Set.MapsTo (c.j a) (D.V.obj a) (D'.V.obj a))

include aligned subset in
/-- 原始式と部分関手の条件から、各底の経路に必要な条件を得る。 -/
theorem valid_at (a : B) : (c.across t s a).Valid :=
  ⟨aligned.at_base a,subset a⟩

/-- 各値写像の自然性を使う擬自然変換。 -/
def alignedComparison
    (endpoint : ∀ {a b : B} (f : a ⟶ b) x,
      (D'.stage s b).P.map ((c.square t s f).records.hom.app x) ≫
        ((c.across t s a).thenDo (D'.move s f)).e.hom.app x =
      ((D.move t f).thenDo (c.across t s b)).e.hom.app x ≫
        (c.square t s f).models.hom.app ((D.stage t a).P.obj x))
    (fixed : ∀ {a b : B} (f : a ⟶ b),
      (c.square t s f).models.hom.app (D.stage t a).a ≫
        ((c.across t s a).thenDo (D'.move s f)).δ.hom =
      ((D.move t f).thenDo (c.across t s b)).δ.hom) :
    FamilyComparison (D.family t aligned.source) (D'.family s aligned.target) :=
  c.comparison t s aligned.source aligned.target (c.valid_at t s aligned subset)
    (fun f => ⟨endpoint f,fixed f,fun x => (aligned.output f x).symm⟩)

end Change
end SHIGURE.Transport.Solution
