import Formal.SHIGURE.Part5.Diagnostics.ImagePhi
import Formal.SHIGURE.Part5.Diagnostics.ImageGamma
import Formal.SHIGURE.Part5.Diagnostics.ImageComponent

/-!
# 構成16.5　持ち上げの始点成分

## Implementation notes

粗辺の持ち上げから細始点を取って成分へ射影し、`onComponent` で商へ降ろす。
混在面で始点そのものの一致を要求すると、退化辺 e01 の両端が異なる場合を扱えない。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible) (e : M.E)

/-- 構成16.5(2) の始点の持ち上げ。命題16.2 の辺の整合性から粗始点上に属する。 -/
private def srcVertex (a : OverEdge m e) : OverVertex m (M.s e) :=
  ⟨K.s a.val, (hm.edge _ _ a.property).1⟩

/-- 構成16.5(2) の `src` 用補題。命題16.2 から得た `mixed_cases` の二場合で、
持ち上げの始点が同じ成分に属することを示す。 -/
private theorem src_mixed (f : OverMixed m e) :
    part (phi m hm (M.s e)) (srcVertex m hm e ((gamma m hm e).s f)) =
    part (phi m hm (M.s e)) (srcVertex m hm e ((gamma m hm e).t f)) := by
  rcases mixed_cases m hm f with ⟨h, _⟩ | ⟨h, _⟩
  · let b : OverVertical m (M.s e) :=
      ⟨K.e01 f.val, h, (congrArg m.v (K.v0 f.val)).trans (hm.edge _ _ f.property.2).1⟩
    refine Eq.trans ?_ ((part_edge (phi m hm (M.s e)) b).trans ?_)
    · exact congrArg (part (phi m hm (M.s e))) (Subtype.ext (K.v0 f.val).symm)
    · exact congrArg (part (phi m hm (M.s e))) (Subtype.ext
        ((K.v1 f.val).trans (congrArg K.s (other_left m hm f h).symm)))
  · exact congrArg (part (phi m hm (M.s e))) (Subtype.ext
      ((K.v0 f.val).symm.trans (congrArg K.s (other_right m hm f h).symm)))

/-- 構成16.5(2) の始点成分写像。命題16.2 の整合性の下で `src_mixed` により降下する。 -/
def src : Component (gamma m hm e) → Component (phi m hm (M.s e)) :=
  onComponent (gamma m hm e) (fun a => part (phi m hm (M.s e)) (srcVertex m hm e a))
    (src_mixed m hm e)

/-- 構成16.5(2) の `src` の計算則。命題16.2 の整合性を満たす比較の任意の持ち上げで使う。 -/
theorem src_part (a : OverEdge m e) :
    src m hm e (part (gamma m hm e) a) =
    part (phi m hm (M.s e)) ⟨K.s a.val, (hm.edge _ _ a.property).1⟩ := rfl

end SHIGURE.Diagnostic.Image
