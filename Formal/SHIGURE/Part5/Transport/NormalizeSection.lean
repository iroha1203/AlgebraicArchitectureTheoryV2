import Formal.SHIGURE.Part5.Transport.Normalize
import Formal.SHIGURE.Part3.QuotientsSymmetry.SplittingIdempotents

/-!
# 定理15.4 と定理9.8 の保存切断

## Implementation notes

第9章の比較射は冪等射と可換であり、Karoubi 圏の射にはさらに像への制限が要る。
そこで式 (9.6) の対象を用い、定理9.8 の単位同型の商成分から、元の意味圏での
商と実際の像の同型を取り出す。定理15.4 の比較は分裂を介して同じ商へ送る。
像の操作・観測には第9章の制限を、Law には商に課された操作語の等式を使う。
一般の部分操作の定義域や関係についての降下は仮定しない。
-/

open CategoryTheory CategoryTheory.Idempotents
noncomputable section
namespace SHIGURE.Transport.Normalization
open QuotientsSymmetry

universe u
variable {E O : Type u} (Z : Splitting (UnarySystem E O))

/-- 定理15.4 で用いる商と像の意味同型。定理9.8 の単位の商成分を両方向に取る。 -/
def sectionImageIso : Z.target ≅ ((splittingToIdempotent _).obj Z).imageSystem where
  hom := (splittingImageUnitIso.hom.app Z).targetMap
  inv := (splittingImageUnitIso.inv.app Z).targetMap
  hom_inv_id := congrArg (fun f : Z ⟶ Z => f.targetMap) (splittingImageUnitIso.hom_inv_id_app Z)
  inv_hom_id := congrArg (fun f : ((splittingToIdempotent _ ⋙ idempotentToSplitting).obj Z)
      ⟶ ((splittingToIdempotent _ ⋙ idempotentToSplitting).obj Z) => f.targetMap)
    (splittingImageUnitIso.inv_hom_id_app Z)

/-- 定理9.8 の代表選択の式。 `sectionImageIso` の順方向は元の切断である。 -/
theorem sectionImageIso_hom_apply (y : Z.target.State) :
    ((sectionImageIso Z).hom.toFun y).val = Z.s.toFun y :=
  splittingImageUnitIso_targetMap_toFun Z y

/-- 定理9.8 の逆方向の式。 `sectionImageIso` の逆射は商写像の制限である。 -/
theorem sectionImageIso_inv_apply (x : Set.range (Z.q ≫ Z.s).toFun) :
    (sectionImageIso Z).inv.toFun x = Z.q.toFun x.val :=
  splittingImageUnitIso_inv_targetMap_toFun Z x

/-- 定理15.4 の像は任意の操作語で閉じる。定義9.7 の意味射が各操作を保つことを使う。 -/
theorem section_image_word_mem (w : List E) (x : Set.range (Z.q ≫ Z.s).toFun) :
    Z.source.word w x.val ∈ Set.range (Z.q ≫ Z.s).toFun := by
  obtain ⟨y, hy⟩ := x.property
  exact ⟨Z.source.word w y, by rw [(Z.q ≫ Z.s).word_comm, hy]⟩

/-- 定理15.4 の量の制限。任意の量を実際の像に制限し商へ移すと、切断への引き戻しになる。 -/
theorem section_image_quantity {A : Type*} (v : Z.source.State → A) (y : Z.target.State) :
    v ((sectionImageIso Z).hom.toFun y).val = v (Z.s.toFun y) :=
  congrArg v (sectionImageIso_hom_apply Z y)

/-- 定理15.4 の観測の制限は、定義9.7 の切断の観測保存により商の観測に一致する。 -/
theorem section_image_observe (y : Z.target.State) :
    Z.source.observe ((sectionImageIso Z).hom.toFun y).val = Z.target.observe y :=
  (section_image_quantity Z Z.source.observe y).trans (Z.s.observe_comm y)

/-- 定理15.4 の像では、商に課された第9章の操作語の Law がそのまま成り立つ。 -/
theorem section_image_word_law (v w : List E)
    (h : ∀ y, Z.target.word v y = Z.target.word w y) :
    let I := ((splittingToIdempotent _).obj Z).imageSystem
    ∀ x, I.word v x = I.word w x := by
  intro I x
  let j := sectionImageIso Z
  have hx : j.hom.toFun (j.inv.toFun x) = x :=
    congrArg (fun f : I ⟶ I => f.toFun x) j.inv_hom_id
  exact (congrArg (I.word v) hx.symm).trans (by
    rw [← j.hom.word_comm, h, j.hom.word_comm, hx])

variable {X : UnarySystem E O} (a : X ≅ Z.source)

/-- 定理15.4 の像の同型を定理9.8 の分裂で商まで延ばす。冪等性は切断の等式から従う。 -/
def sectionComparisonIso :
    (⟨X, induced a (Z.q ≫ Z.s), induced_idem a _ Z.composite_idempotent⟩ :
      Karoubi (UnarySystem E O)) ≅ (toKaroubi _).obj Z.target :=
  imageIso a _ Z.composite_idempotent ≪≫
    splitIso _ Z.q Z.s Z.section_q rfl Z.composite_idempotent

/-- 定理15.4 の `sectionComparisonIso` の順射は、比較の後に元の商を取る射である。 -/
theorem sectionComparisonIso_hom :
    (sectionComparisonIso Z a).hom.f = a.hom ≫ Z.q := by
  change (a.hom ≫ Z.q ≫ Z.s) ≫ Z.q = _
  rw [Category.assoc, Category.assoc, Z.section_q, Category.comp_id]

/-- 定理15.4 の `sectionComparisonIso` の逆射は、保存切断を比較の逆射で戻す射である。 -/
theorem sectionComparisonIso_inv :
    (sectionComparisonIso Z a).inv.f = Z.s ≫ a.inv := by
  change Z.s ≫ (Z.q ≫ Z.s) ≫ a.inv = _
  rw [← Category.assoc, ← Category.assoc, Z.section_q, Category.id_comp]

/-- 定理15.4 の β は、商への比較を定理9.8 の実際の像に移し、元の系に含めた射に一致する。 -/
theorem sectionComparisonIso_hom_imageInclusion :
    (sectionComparisonIso Z a).hom.f ≫ (sectionImageIso Z).hom ≫
      ((splittingToIdempotent _).obj Z).imageInclusion = beta a (Z.q ≫ Z.s) := by
  rw [sectionComparisonIso_hom]
  apply UnarySystem.Hom.ext
  funext x
  exact sectionImageIso_hom_apply Z (Z.q.toFun (a.hom.toFun x))

/-- 定理15.4 の γ は、定理9.8 の像への射影から商を経て比較の逆射を取る合成に一致する。 -/
theorem sectionComparisonIso_imageProjection_inv :
    ((splittingToIdempotent _).obj Z).imageProjection ≫ (sectionImageIso Z).inv ≫
      (sectionComparisonIso Z a).inv.f = gamma a (Z.q ≫ Z.s) := by
  rw [sectionComparisonIso_inv]
  change (Z.q ≫ Z.s) ≫ Z.q ≫ Z.s ≫ a.inv = _
  rw [← Category.assoc Z.q Z.s a.inv, ← Category.assoc, Z.composite_idempotent]
  rfl

end SHIGURE.Transport.Normalization
