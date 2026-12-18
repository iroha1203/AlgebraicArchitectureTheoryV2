import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates
import Formal.SHIGURE.Part5.Transport.ModeCopyingRow

/-!
# 定理14.5　固定係数を層として保つ複製実現

## Implementation notes

係数の各層を元のモデルから取り出し、その族を固定する。
指定事実のテストが部分開集合に限られても、係数に対する射は層全体で恒等となる。
-/

open CategoryTheory AlgebraicGeometry Opposite
open SHIGURE.Copying SHIGURE.SemanticChanges
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.CopyingTest

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (l : ∀ a, Probe.Labels (r.obj a).lang)
  (X : Scheme.{u}) (U : (Over X)ᵒᵖ)

/-- 指定された sort での複製モデルの層。 -/
def carriers (T : Theory.{u}) (s : I → T.signature.SortType) :
    CopyingTheory.Models T X ⥤ (I → ZariskiSheaf X) where
  obj A i := A.obj.carrier (s i)
  map f i := f.hom.onSort (s i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 理論間で全ての係数層を比較する。 -/
def coefficients : Row.Carrier (models r X) (I → ZariskiSheaf X) where
  read a := carriers X (r.obj a).lang.P.theory
    ((r.obj a).lang.embed.val.onSort ∘ (r.obj a).lang.coeff)
  square {a b} f := by
    have h : (r.map f).lang.names.onSort ∘ (r.obj a).lang.embed.val.onSort ∘ (r.obj a).lang.coeff =
        (r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff := by
      funext i
      exact (congrArg (fun n => n.onSort ((r.obj a).lang.coeff i))
        (r.map f).lang.include_values).trans
          (congrArg (r.obj b).lang.embed.val.onSort ((r.map f).lang.coeff i))
    exact congrArg (carriers X (r.obj b).lang.P.theory) h

/-- 係数層を固定した複製実現の完全輸送。 -/
def fixedTransport (N : I → ZariskiSheaf X) {a b : J} (e : a ≅ b) :
    ((row r l X U).fixedProjection (coefficients r X) N).Fiber a ≌
      ((row r l X U).fixedProjection (coefficients r X) N).Fiber b :=
  (row r l X U).fixedTransport (coefficients r X) N e

/-- 係数層の同定による射は各テストでも元を固定する。 -/
private theorem fixed_point {E F : I → ZariskiSheaf X} (p : E = F)
    (i : I) (x : (E i).val.obj U) :
    HEq (((eqToHom p) i).val.app U x) x := by
  cases p
  rfl

/-- 元の同型に課した係数固定から、読み取りに必要な全ての恒等条件を得る。 -/
def coordinates {b : J} {A B : (models r X).obj (op b)} (t : A ≅ B)
    (p : ((coefficients r X).read b).obj A = ((coefficients r X).read b).obj B)
    (h : ((coefficients r X).read b).map t.hom = eqToHom p) :
    (row r l X U).FixedCoordinates (coefficients r X) b A where
  obj := B
  iso := t
  carrier := p
  identity := h
  fixed i := by
    refine ⟨congrArg (fun E : I → ZariskiSheaf X => (E i).val.obj U) p, fun x => ?_⟩
    change HEq (((((coefficients r X).read b).map t.hom) i).val.app U x) x
    rw [h]
    exact fixed_point X U p i x

end SHIGURE.Transport.Exact.CopyingTest
