import Formal.SHIGURE.Part1.Pullback

/-!
# 定理14.2　指定入力での環値残差

## Implementation notes

等式の順序と両辺の定義域を第1章の OrderedEquation から引き継ぐ。
翻訳後の入力の所属は正の式と項のグラフで示す。値 sort 上の可換環構造
だけを使うことで、環演算の記号が項へ翻訳される場合も扱える。
-/

universe u
namespace SHIGURE.Transport

variable {S T : Theory.{u}} (i : Interpretation S T) (B : Model T)
  (q : OrderedEquation S.signature)

/-- 指定された前件と左右の順を変えずに式を翻訳する。 -/
def translateEquation : OrderedEquation T.signature where
  context := q.context.map i.onSort
  result := i.onSort q.result
  input := i.translation.formula q.input
  left := i.translation.term q.left
  right := i.translation.term q.right

/-- 引き戻し側の指定入力と翻訳側の指定入力が、両項の定義域を含めて一致する。 -/
theorem joint_iff (x : Assignment (i.pullbackModel B).obj.carrier q.context) :
    x ∈ q.jointInputs (i.pullbackModel B).obj ↔
      x.mapSorts i.onSort ∈ (translateEquation i q).jointInputs B.obj :=
  and_congr (i.pullback_formula_iff _ B.property q.input x)
    (and_congr (i.pullback_mem_domain_iff _ B.property q.left x)
      (i.pullback_mem_domain_iff _ B.property q.right x))

/-- 第2章のモデル引き戻しの入力を元のモデルでの翻訳式に渡す。 -/
def translateInput (x : q.jointInputs (i.pullbackModel B).obj) :
    (translateEquation i q).jointInputs B.obj :=
  ⟨x.val.mapSorts i.onSort, (joint_iff i B q x.val).mp x.property⟩

/-- 両項の評価の一意性から、引き戻しでの残差は翻訳した等式の残差になる。 -/
theorem pullback_residual [r : CommRing (B.obj.carrier (i.onSort q.result))]
    (x : q.jointInputs (i.pullbackModel B).obj) :
    @OrderedEquation.residual _ q (i.pullbackModel B).obj r x =
      @OrderedEquation.residual _ (translateEquation i q) B.obj r (translateInput i B q x) := by
  have hl := q.leftValue_mem (i.pullbackModel B).obj x
  have hr := q.rightValue_mem (i.pullbackModel B).obj x
  have hl' := (Term.mem_eval_iff _ _ _ _).mpr
    ((i.pullback_evaluates_iff _ B.property q.left x.val _).mp
      ((Term.mem_eval_iff _ _ _ _).mp hl))
  have hr' := (Term.mem_eval_iff _ _ _ _).mpr
    ((i.pullback_evaluates_iff _ B.property q.right x.val _).mp
      ((Term.mem_eval_iff _ _ _ _).mp hr))
  exact congrArg₂ (fun a b : B.obj.carrier (i.onSort q.result) => a - b)
    (Part.mem_unique hl' ((translateEquation i q).leftValue_mem B.obj (translateInput i B q x)))
    (Part.mem_unique hr' ((translateEquation i q).rightValue_mem B.obj (translateInput i B q x)))

/-- 係数写像が値 sort で作用するとき、同じ指定入力に対して二つの変更を合成する。 -/
theorem change_residual {A : Structure S.signature}
    [CommRing (A.carrier q.result)] [r : CommRing (B.obj.carrier (i.onSort q.result))]
    (h : StructureMap A (i.pullbackModel B).obj)
    (b : A.carrier q.result →+* B.obj.carrier (i.onSort q.result))
    (value : ∀ x, b x = h.onSort q.result x) (x : q.jointInputs A) :
    @OrderedEquation.residual _ (translateEquation i q) B.obj r (translateInput i B q (q.mapInput h x)) =
      b (q.residual A x) := by
  letI : CommRing ((i.pullbackModel B).obj.carrier q.result) := r
  exact (pullback_residual i B q _).symm.trans
    ((q.residual_map h b value x).symm.trans (value _).symm)

end SHIGURE.Transport
