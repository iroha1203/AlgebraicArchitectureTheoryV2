import Formal.SHIGURE.Part1.ObservedModels
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# 設定14.1　観測値域を変更する関手

## Implementation notes

第2章の ObservedModel に対して各観測を後合成し、すべての sort の
構造保存射は元のものを使う。固定値のあるモデルへの埋め込みで値成分を
確認し、個々の観測写像を取り出す関手に沿って Over.map と比較する。
-/

universe u
open CategoryTheory
namespace SHIGURE.Transport

variable {T : Theory.{u}} (o : ObservationShape T.signature)
  {V : o.Index → Type u} (v : ∀ j, o.Value j → V j)

/-- 状態の sort と観測の位置を保って値の型を替える。 -/
def changeShape {sig : Signature.{u}} (p : ObservationShape sig) (W : p.Index → Type u) :
    ObservationShape sig := { p with Value := W }

/-- 各値域の写像は観測を備えたモデルの圏の間に関手を誘導する。 -/
def changeValues : ObservedModel T o ⥤ ObservedModel T (changeShape o V) where
  obj A := ⟨A.model, fun j => v j ∘ A.observe j⟩
  map f := ObservedModel.Hom.mk (ObservedModel.Hom.modelHom (shape := o) f)
    (fun j x => congrArg (v j) (ObservedModel.Hom.commutes (shape := o) f j x))
  map_id _ := ObservedModel.Hom.ext rfl
  map_comp _ _ := ObservedModel.Hom.ext rfl

/-- 各原始観測の可換式は、与えられたモデル射が値域変更後の射を定めるための
必要十分条件である。 -/
theorem observed_arrow_iff (A : ObservedModel T o) (B : ObservedModel T (changeShape o V))
    (h : A.model ⟶ B.model) :
    (∃ f : ObservedModel.Hom ((changeValues o v).obj A) B, f.modelHom = h) ↔
      ∀ j x, B.observe j (h.hom.onSort (o.source j) x) = v j (A.observe j x) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact f.commutes
  · exact fun square => ⟨ObservedModel.Hom.mk h square, rfl⟩

/-- 第2章の固定データ表示でも、全状態成分が元のままで各値成分は恒等となる。 -/
theorem changeValues_components {A B : ObservedModel T o} (f : A ⟶ B) :
    let g := ObservedModel.encodeHom ((changeValues o v).map f)
    (∀ s x, g.modelHom.hom.onSort (.inl s) x =
        (ObservedModel.Hom.modelHom (shape := o) f).hom.onSort s x) ∧
      (∀ j (y : V j), g.modelHom.hom.onSort (.inr j) y = y) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- 位置を一つ固定して、観測されたモデルから状態写像とその可換式を取り出す。 -/
def projectObservation (j : o.Index) : ObservedModel T o ⥤ Over (o.Value j) where
  obj A := Over.mk (asHom (A.observe j))
  map f := Over.homMk (asHom ((ObservedModel.Hom.modelHom (shape := o) f).hom.onSort (o.source j)))
    (by ext x; exact ObservedModel.Hom.commutes (shape := o) f j x)
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- 構造保存射を保った値域変更を一つの観測へ射影すると後合成関手になる。 -/
theorem project_changeValues (j : o.Index) :
    changeValues o v ⋙ projectObservation (T := T) (changeShape o V) j =
      projectObservation o j ⋙ Over.map (asHom (v j)) := by
  refine Functor.ext (fun _ => rfl) ?_
  intro A B f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end SHIGURE.Transport
