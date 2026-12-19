import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopy

/-!
# 構成14.10b　局所的な印の貼り合わせ

## Implementation notes

任意の被覆篩に対し整合する局所切断を貼り合わせる。
層の全ての射に関する自然性を示し、印・状態写像・観測・比較射に使う。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {U : Over X} {W : Over Y} {H : Over Z}
    (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U)

variable {A B : ZariskiSheaf X} {R : Sieve U}
    (h : R ∈ (Scheme.zariskiTopology.over X) U)

/-- 相対テストの被覆ごとの層条件。 -/
theorem sheaf (A : ZariskiSheaf X) {R : Sieve U} (h : R ∈ (Scheme.zariskiTopology.over X) U) :
    Presieve.IsSheafFor A.val R.arrows :=
  (isSheaf_iff_isSheaf_of_type _ _ |>.mp A.cond) R h

/-- 局所分裂座標から戻した、重なりで整合する印の貼り合わせ。 -/
def glue (h : R ∈ (Scheme.zariskiTopology.over X) U)
    (x : Presieve.FamilyOfElements A.val R.arrows) (hx : x.Compatible) :
    (sections U).obj A :=
  (sheaf A h).amalgamate x hx

variable (x : Presieve.FamilyOfElements A.val R.arrows) (hx : x.Compatible)

/-- 貼り合わせた印を任意の被覆片で読むとその片の印となる。 -/
theorem restrict_glue {L : Over X} (i : L ⟶ U) (hi : R i) :
    A.val.map i.op (glue h x hx) = x i hi :=
  (sheaf A h).valid_glue hx i hi

/-- 全ての層の射が印の貼り合わせと可換する。 -/
theorem map_glue (p : A ⟶ B) :
    (sections U).map p (glue h x hx) = glue h (x.map p.val) (hx.map p.val) :=
  ((sheaf B h) _ (hx.map p.val)).unique (((sheaf A h).isAmalgamation hx).map p.val)
    ((sheaf B h).isAmalgamation (hx.map p.val))

/-- 被覆上で一致した大域切断は一致する。 -/
theorem separated (h : R ∈ (Scheme.zariskiTopology.over X) U)
    {a b : (sections U).obj A}
    (e : ∀ ⦃L⦄ (i : L ⟶ U), R i → A.val.map i.op a = A.val.map i.op b) : a = b :=
  (sheaf A h).isSeparatedFor.ext e

end SHIGURE.Transport.Execution.Marked.Change.Copy
