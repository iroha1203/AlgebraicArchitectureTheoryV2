import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates
import Formal.SHIGURE.Part5.Transport.ModePolynomialRow

/-!
# 定理14.5　固定係数を層として保つ多項式実現

## Implementation notes

係数の各層を元のモデルから取り出し、その族を固定する。
指定事実のテストが部分開集合に限られても、係数に対する射は層全体で恒等となる。
-/

open CategoryTheory AlgebraicGeometry Opposite
open SHIGURE.PolynomialRealizations SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.PolynomialTest

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K)
  [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Rel]
  [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Partial]
  (X W : Scheme.{u}) (q : W ⟶ X)

/-- 指定された sort での多項式モデルの加群層。 -/
def carriers (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] (s : I → T.signature.SortType) :
    LocallyFreePolynomialModels X T ⥤ (I → X.Modules) where
  obj A i := A.str.carrier (s i)
  map f i := f.onSort (s i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 理論間で全ての係数加群層を比較する。 -/
def coefficients : Row.Carrier (models r X) (I → X.Modules) where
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

/-- 係数加群層を固定した多項式実現の完全輸送。 -/
def fixedTransport (N : I → X.Modules) {a b : J} (e : a ≅ b) :
    ((row r W q).fixedProjection (coefficients r X) N).Fiber a ≌
      ((row r W q).fixedProjection (coefficients r X) N).Fiber b :=
  (row r W q).fixedTransport (coefficients r X) N e

/-- 係数加群層の同定による射は各テストでも元を固定する。 -/
private theorem fixed_point {E F : I → X.Modules} (p : E = F)
    (i : I) (x : ModulePoint (E i) q) :
    HEq (x ≫ (Scheme.Modules.pullback q).map ((eqToHom p) i)) x := by
  cases p
  change HEq (x ≫ (Scheme.Modules.pullback q).map (𝟙 (E i))) x
  rw [CategoryTheory.Functor.map_id,Category.comp_id]

/-- 元の同型に課した係数固定から、読み取りに必要な全ての恒等条件を得る。 -/
def coordinates {b : J} {A B : (models r X).obj (op b)} (t : A ≅ B)
    (p : ((coefficients r X).read b).obj A = ((coefficients r X).read b).obj B)
    (h : ((coefficients r X).read b).map t.hom = eqToHom p) :
    (row r W q).FixedCoordinates (coefficients r X) b A where
  obj := B
  iso := t
  carrier := p
  identity := h
  fixed i := by
    refine ⟨congrArg (fun E : I → X.Modules => ModulePoint (E i) q) p, fun x => ?_⟩
    change HEq (x ≫ (Scheme.Modules.pullback q).map ((((coefficients r X).read b).map t.hom) i)) x
    rw [h]
    exact fixed_point X W q p i x

end SHIGURE.Transport.Exact.PolynomialTest
