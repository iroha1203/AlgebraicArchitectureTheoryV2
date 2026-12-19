import Formal.SHIGURE.Part5.Transport.IntertwiningComposition
import Formal.SHIGURE.Part5.Transport.IntertwiningCompositionSingle

/-!
# 構成14.10c　比較する翻訳の同一環内の整合性

## Implementation notes

理論の商で一致する二つの項は Law を満たさない構造では異なる値を取り得る。
定義8.1 で生比較が亜群であるという指定のうち、単位と積で選ばれた項が
原始構造を保つ部分だけを分離する。固定翻訳ではこれも原始保存から従う。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining

variable {D : Input k} {t : Terms D}

/-- 逆行列を二度取ると、指定された翻訳と元の全行列に戻る。 -/
theorem symm_symm {i j : D.Index} (a : Label D R i j) : a.symm.symm = a := by
  calc
    _ = a.symm.symm.trans (a.symm.trans a) := by rw [Label.symm_trans,Label.trans_identity]
    _ = a := by rw [← Label.trans_assoc,Label.symm_trans,Label.identity_trans]

/-- 逆比較は二方向の条件を入れ替える。 -/
theorem matches_symm {x y : Raw D R} {f : Label D R x.index y.index} (h : Matches t x y f) :
    Matches t y x f.symm := ⟨h.2,by rw [symm_symm]; exact h.1⟩

/-- 積の逆行列は逆行列を逆順に掛ける。 -/
theorem symm_transpose {i j l : D.Index} (f : Label D R i j) (g : Label D R j l) :
    (f.trans g).symm = g.symm.trans f.symm := by
  have e : (f.trans g).trans (g.symm.trans f.symm) = Label.identity D R i := by
    rw [Label.trans_assoc, ← Label.trans_assoc g, Label.trans_symm, Label.identity_trans,
      Label.trans_symm]
  calc
    _ = (f.trans g).symm.trans ((f.trans g).trans (g.symm.trans f.symm)) := by
      rw [e,Label.trans_identity]
    _ = _ := by rw [← Label.trans_assoc, Label.symm_trans, Label.identity_trans]

/-- 定義8.1 で指定した生比較について、同じ環での代表項の単位と積の整合。 -/
structure Coherent (t : Terms D) (R : Type u) [CommRing R] : Prop where
  /-- 恒等の翻訳が原始構造に恒等として作用する。 -/
  unit (x : Raw D R) : Primitive t x x (Label.identity D R x.index)
  /-- 比較の合成を表す指定項で原始写像の保存式が成立する。 -/
  product {x y z : Raw D R} {f : Label D R x.index y.index} {g : Label D R y.index z.index} :
    Matches t x y f → Matches t y z g → Primitive t x z (f.trans g)

/-- 固定翻訳では、同じ環での代表の整合は仮定なしに成立する。 -/
theorem coherent_single (P : PolynomialDiagramSpec k) (R : Type u) [CommRing R] :
    Coherent (sameTerms P) R where
  unit x := (forward_id P x).primitive
  product h l := primitive_trans P h.1.primitive l.1.primitive

/-- 名の輸送の恒等則を使い、同じ宣言の全ベクトルを回復する。 -/
theorem pins_id {i : D.Index} {N : D.Index → D.shape.Vertex → Type u}
    {pos : (a : D.Index) → (v : D.shape.Vertex) → N a v →
      (theory D a v).obj.signature.SortType}
    (A : OriginalNameIndex D.spec D.shape D.same D.original.theory N pos) :
    Pins (Label.identity D R i) A := by
  intro K _ _ v p
  let F := (A.toRankedLabels D.original.rank_map v).vectors K
  let pt : F.obj i → Point D i v K := fun q => ⟨pos i v q.1,q.2⟩
  rw [act_id]
  exact congrArg pt (FunctorToTypes.map_id_apply F p).symm

/-- 恒等の全比較。 -/
theorem identity (c : Coherent t R) (x : Raw D R) :
    Matches t x x (Label.identity D R x.index) := by
  have h : Forward t x x (Label.identity D R x.index) := by
    refine ⟨c.unit x,?_,pins_id _,pins_id _,pins_id _,?_⟩
    · intro e K _ _ p
      rw [act_id,act_id]
      rfl
    intro K _ _ v p
    rw [act_id]
    exact congrArg (value x v K) (congrFun (D.original.parameter.map_id x.index v) p).symm
  exact ⟨h,by rw [symm_id]; exact h⟩

/-- 全比較の積。 -/
theorem product (c : Coherent t R) {x y z : Raw D R}
    {f : Label D R x.index y.index} {g : Label D R y.index z.index}
    (hf : Matches t x y f) (hg : Matches t y z g) : Matches t x z (f.trans g) := by
  refine ⟨forward_trans hf.1 hg.1 (c.product hf hg),?_⟩
  rw [symm_transpose]
  exact forward_trans hg.2 hf.2 (c.product (matches_symm hg) (matches_symm hf))


end Intertwining
end SHIGURE.Transport.Constraint
