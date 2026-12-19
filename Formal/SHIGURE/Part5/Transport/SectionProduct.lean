import Formal.SHIGURE.Part5.Transport.SectionCriterion

/-!
# 第15章 §15.5　直積での群切断

## Implementation notes

第一射影に対し第二座標を単位に固定して選択する。二つの群の可換性を仮定しない。
-/

noncomputable section
namespace SHIGURE.Transport.Lifting

variable (G Q : Type*) [Group G] [Group Q]

/-- §15.5 の全射の例。第一射影は任意の二群で全射になる。 -/
theorem fst_surjective : Function.Surjective (MonoidHom.fst Q G) :=
  fun q => ⟨(q, 1), rfl⟩

/-- §15.5 の選択の例。第一射影の各繊維で第二成分を単位に固定する。 -/
def productSection : (extension (MonoidHom.fst Q G) (fst_surjective G Q)).Section where
  toFun q := (q, 1)
  rightInverse_rightHom _ := rfl

/-- §15.5 の直積での選択の値。 -/
theorem productSection_apply (q : Q) : productSection G Q q = (q, 1) := rfl

/-- §15.5 の直積での選択は全ての対でずれが消える。 -/
theorem product_defect (x y : Q) : defect (productSection G Q) x y = 1 := by
  rw [defect_eq_one_iff, productSection_apply, productSection_apply, productSection_apply,
    Prod.mk_mul_mk, one_mul]

/-- §15.5 の判定から、この選択自体が群切断となる。 -/
theorem product_splitting :
    ∃ t : (extension (MonoidHom.fst Q G) (fst_surjective G Q)).Splitting,
      t.toSection = productSection G Q :=
  (defect_eq_one_iff_exists_splitting (productSection G Q) rfl).mp (product_defect G Q)

end SHIGURE.Transport.Lifting
