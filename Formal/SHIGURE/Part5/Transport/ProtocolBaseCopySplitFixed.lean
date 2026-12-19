import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitSolutions
import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixedSquare

/-!
# 構成14.10b　複製解の固定同定と局所分裂

## Implementation notes

解の固定端と指定部分の端を独立に選ぶ。
両者の分裂を入力に追加せず、同定で結ばれた実際の図式から導く。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}}
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ ZariskiSheaf X}
    {U : Over X} {W : Over Y}
variable (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U) (j : L ⥤q V)
    (d : Probe O (sections U)) (r : ∀ i : d.J, Set ((sections W).obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo ((mark f g).app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 固定端の対象自身も複製実現となる。 -/
theorem split_endpoint (x : d.Sol p a) (h : onCopies d p a x) : split O a.of := by
  apply (split_iff_of_iso x.fst.iso.hom.iso).mp
  cases p
  · exact h.1
  · exact h.2

variable {K : Type t} [Category.{w} K] (b : K ⥤ Paths L) (s : EndpointChoice)
    (D : Over (b ⋙ paths j ⋙ O))

/-- 解に同定を加えた指定部分も同じ被覆で分裂する。 -/
theorem split_fixed (x : d.WithFixed p a (b ⋙ paths j) s D) (h : onCopies d p a x.fst) :
    split (b ⋙ paths j ⋙ O) D := by
  apply (split_iff_of_iso x.iso).mp
  cases s
  · exact split_reindex (b ⋙ paths j) h.1
  · exact split_reindex (b ⋙ paths j) h.2

/-- 辺を忘れて係数変更した後も、指定された部分と解の両端は複製実現である。 -/
theorem fixed_across_split (x : d.WithFixed p a (b ⋙ paths j) s D) (h : onCopies d p a x.fst) :
    split _ ((models (pull f) (b ⋙ paths j ⋙ O)).obj D) ∧
    onCopies ((target (pull f) (sections W) d r).keep j) p
      ((select j (O ⋙ pull f)).core.obj ((models (pull f) O).core.obj a))
      ((fixedAcross (pull f) (mark f g) j d r hr p a b s D).obj x).fst :=
  ⟨split_pull f (split_fixed j d p a b s D x h),
    ends_send f g (ends_keep j (x := x.fst.fst.fst.obj) (h := x.fst.fst.fst.property) h)⟩

/-- 係数変更を先に施しても、固定同定の交換式の両辺を複製実現で読むことができる。 -/
theorem fixed_down_split (x : d.WithFixed p a (b ⋙ paths j) s D) (h : onCopies d p a x.fst) :
    onCopies ((target (pull f) (sections W) d r).keep j) p
      ((select j (O ⋙ pull f)).core.obj ((models (pull f) O).core.obj a))
      ((fixedDown (pull f) (mark f g) j d r hr p a b s D).obj x).fst :=
  ends_keep j (ends_send f g (x := x.fst.fst.fst.obj) (h := x.fst.fst.fst.property) h)

end SHIGURE.Transport.Execution.Marked.Change.Copy
