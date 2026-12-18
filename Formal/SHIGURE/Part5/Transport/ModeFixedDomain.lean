import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates
import Formal.SHIGURE.Part5.Transport.ModeDomainRow

/-!
# 定理14.5　係数加群を固定した指定定義域付き図式の輸送

## Implementation notes

係数の加群構造も同じまま輸送するため、元の線形写像を取り出す。
関係と定義域の保存条件は元の図式の射から継承する。
-/

open CategoryTheory Opposite
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest

variable {k : Type u} [CommRing k] {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, TensorTest.Equations k (core (r.obj a).lang.P.signature))
  (d : PresentationData r L)

/-- 元の加群とその間の線形写像を取り出す。 -/
def carriers (a : J) (s : I → (r.obj a).lang.P.signature.SortType) :
    (models r L d).obj (op a) ⥤ (I → ModuleCat.{u} k) where
  obj A i := A.obj.carrier (s i)
  map f i := f.hom.val (s i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 原始対応は係数加群を固定する。 -/
def coefficients : Row.Carrier (models r L d) (I → ModuleCat.{u} k) where
  read a := carriers r L d a ((r.obj a).lang.embed.val.onSort ∘ (r.obj a).lang.coeff)
  square {a b} f := by
    have h : (r.map f).lang.names.onSort ∘ (r.obj a).lang.embed.val.onSort ∘ (r.obj a).lang.coeff =
        (r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff := by
      funext i
      exact (congrArg (fun n => n.onSort ((r.obj a).lang.coeff i))
        (r.map f).lang.include_values).trans
          (congrArg (r.obj b).lang.embed.val.onSort ((r.map f).lang.coeff i))
    exact congrArg (carriers r L d b) h

/-- 係数加群を固定したまま、指定事実を伴う実現を運ぶ。 -/
def fixedTransport (N : I → ModuleCat.{u} k) {a b : J} (e : a ≅ b) :
    ((row r L d).fixedProjection (coefficients r L d) N).Fiber a ≌
      ((row r L d).fixedProjection (coefficients r L d) N).Fiber b :=
  (row r L d).fixedTransport (coefficients r L d) N e

/-- 同じ係数加群上での座標同型。 -/
def coordinates {b : J} {A B : (models r L d).obj (op b)} (t : A ≅ B)
    (p : ((coefficients r L d).read b).obj A = ((coefficients r L d).read b).obj B)
    (h : ((coefficients r L d).read b).map t.hom = eqToHom p) :
    (row r L d).FixedCoordinates (coefficients r L d) b A where
  obj := B
  iso := t
  carrier := p
  identity := h
  fixed i := by
    refine ⟨congrArg (fun E : I → ModuleCat.{u} k => (E i : Type u)) p, fun x => ?_⟩
    change HEq (((((coefficients r L d).read b).map t.hom) i) x) x
    rw [h]
    exact (show ∀ {E F : I → ModuleCat.{u} k} (e : E = F) (y : E i),
        HEq (((eqToHom e) i) y) y from by intro E F e y; cases e; rfl) p x

end SHIGURE.Transport.Exact.DomainTest
