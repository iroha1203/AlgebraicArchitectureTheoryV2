import Formal.SHIGURE.Part5.Transport.GlobalTransport
import Formal.SHIGURE.Part5.Transport.ModeFixedPolynomial

/-!
# 構成14.4・定理14.5　多項式実現の値加群層を保つ輸送

## Implementation notes

設定7.1 の有限局所自由多項式モデルから、各値 sort の加群層とその射を直接読む。
指定した一つのテストで射の一致を判定すると、基底の他の成分での変更を検出できない。
そこで値の射は元の加群層で指定し、全テストでの点への作用を同じ射から計算する。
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
  (X : Scheme.{u})

/-- 設定7.1 の任意のテストに引き戻した加群層の点を読む関手。 -/
def points (U : Over X) : X.Modules ⥤ Type u :=
  Scheme.Modules.pullback U.hom ⋙ coyoneda.obj (op (SchemeDescent.unitModule U.left))

/-- 構成14.4 の値 sort に対応する加群層を第7章のモデルから取り出す。
多項式方式の署名に対する制限は設定7.1 に従う。 -/
def globalOutput : Row.Output r (models r X) X.Modules where
  read a s := carrier (X := X) (T := (r.obj a).lang.P.theory)
    ((r.obj a).lang.embed.val.onSort s)
  square {_ b} f s :=
    congrArg (carrier (X := X) (T := (r.obj b).lang.P.theory))
      (congrArg (fun n => n.onSort s) (r.map f).lang.include_values)

/-- 加群層の同定を射の終域に施しても、各テストでの点の像は変わらない。 -/
private theorem points_move (U : Over X) {E F G : X.Modules} (g : E ⟶ F)
    (p : F = G) (x : ModulePoint E U.hom) :
    HEq ((points X U).map (g ≫ eqToHom p) x) ((points X U).map g x) := by
  cases p
  rw [eqToHom_refl, Category.comp_id]

/-- 構成14.4 の射を値 sort に制限した作用は、元の加群層の射の点への作用に一致する。 -/
private theorem points_map (U : Over X) {A B : Row.TotalModel (models r X)} (f : A ⟶ B) :
    (ValueFamily.evaluate (points X U)).map ((globalOutput r X).total.map f) =
      (ValueFamily.underlying I).map ((row r U.left U.hom).evaluation.display.values.map f) := by
  refine ValueFamily.Hom.ext rfl fun s => heq_of_eq ?_
  funext x
  apply Eq.symm
  apply eq_of_heq
  refine (Values.restrict_apply ((row r U.left U.hom).evaluation.functor.map f) s x).trans ?_
  refine ((row r U.left U.hom).state_apply f ((r.obj A.base).lang.embed.val.onSort s) x).trans ?_
  exact (points_move X U (((globalOutput r X).read A.base s).map f.fiber)
    ((globalOutput r X).same f.base s B.fiber) x).symm

/-- 構成14.4 の値の射から係数成分を取ると、固定係数を読む関手の射を得る。 -/
private theorem coefficients_map {A B : Row.TotalModel (models r X)} (f : A ⟶ B) :
    (ValueFamily.coefficients I X.Modules).map ((globalOutput r X).total.map f) =
      (coefficients r X).total.map f := by
  funext i
  let g := ((coefficients r X).read A.base).map f.fiber i
  let p := (globalOutput r X).same f.base ((r.obj A.base).lang.coeff i) B.fiber
  let q := congrArg ((globalOutput r X).total.obj B).carrier ((r.map f.base).lang.coeff i)
  let w := (coefficients r X).same f.base B.fiber
  change (g ≫ eqToHom p) ≫ eqToHom q = g ≫ (eqToHom w) i
  rw [Category.assoc, eqToHom_trans, CategoryTheory.Functor.eqToHom_proj]

/-- 構成14.4 で同じ多項式実現の射から、値加群層、全テストでの作用、係数の射を得る。 -/
def globalMatch : Row.Match (points X) (fun U => row r U.left U.hom) (coefficients r X) where
  output := globalOutput r X
  same _ _ := rfl
  square U {_ _} f := (Category.comp_id _).trans ((points_map r X U f).trans (Category.id_comp _).symm)
  coeff _ := rfl
  scalar f := (Category.comp_id _).trans ((coefficients_map r X f).trans (Category.id_comp _).symm)

/-- 定理14.5 の多項式方式。指定テストと固定係数に整合する底の値表示を用い、
加群層全体で指定された値写像と可換な実現の圏の随伴同値を得る。 -/
def globalTransport (U : Over X) (N : I → X.Modules) (O : J ⥤ Tested I (points X))
    (s : O ⋙ Tested.probe I (points X) U = Row.specified r N) {a b : J} (e : a ≅ b) :
    ((globalMatch r X).projection U N O s).Fiber a ≌
      ((globalMatch r X).projection U N O s).Fiber b :=
  (globalMatch r X).transport U N O s e

end SHIGURE.Transport.Exact.PolynomialTest
