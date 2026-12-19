import Formal.SHIGURE.Part5.Diagnostics.ImagePhi
import Formal.SHIGURE.Part5.Diagnostics.ImageGamma
import Formal.SHIGURE.Part5.Diagnostics.ImageComponent

/-!
# 構成16.5　粗辺の持ち上げ成分から終点の成分への写像

## Implementation notes

混在面の e12 が退化すると、二つの持ち上げの終点は e12 で結ばれる別の頂点でもよい。
頂点への写像は一般に成分上に降りないため、先に終点の成分を取り、
`onComponent` で混在面ごとの一致を使う。代表辺を選ぶ必要はない。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible) (e : M.E)

/-- 構成16.5 (2) の終点成分写像。命題16.2 の整合的なセル対応と粗辺を入力とし、
混在面の二つの型は `mixed_cases` から得る。 -/
def tgt : Component (gamma m hm e) → Component (phi m hm (M.t e)) :=
  onComponent (gamma m hm e) (fun (a : OverEdge m e) =>
    part (phi m hm (M.t e)) ⟨K.t a.val, (hm.edge _ _ a.property).2⟩) (by
      intro f
      rcases mixed_cases m hm f with ⟨h01, _⟩ | ⟨h01, h12⟩
      · exact congrArg (part (phi m hm (M.t e))) (Subtype.ext
          ((K.v2 f.val).trans (congrArg K.t (other_left m hm f h01)).symm))
      · let a : OverVertical m (M.t e) := ⟨K.e12 f.val, h12,
          (congrArg m.v (K.v1 f.val).symm).trans (hm.edge _ _ h01).2⟩
        refine Eq.trans ?_ (Eq.trans (part_edge (phi m hm (M.t e)) a).symm ?_)
        · exact congrArg (part (phi m hm (M.t e))) (Subtype.ext (K.v2 f.val))
        · exact congrArg (part (phi m hm (M.t e))) (Subtype.ext
            ((K.v1 f.val).symm.trans (congrArg K.t (other_right m hm f h01)).symm)))

/-- 構成16.5 (2) の `tgt` の計算則。粗辺の持ち上げ `a` の終点が正しい
ファイバーに属することは命題16.2 の辺整合性から従う。 -/
theorem tgt_part (a : OverEdge m e) :
    tgt m hm e (part (gamma m hm e) a) =
      part (phi m hm (M.t e)) ⟨K.t a.val, (hm.edge _ _ a.property).2⟩ := rfl

end SHIGURE.Diagnostic.Image
