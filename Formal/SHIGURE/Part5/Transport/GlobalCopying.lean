import Formal.SHIGURE.Part5.Transport.GlobalTransport
import Formal.SHIGURE.Part5.Transport.ModeFixedCopying

/-!
# 構成14.4・定理14.5　複製実現での観測値の層と完全輸送

## Implementation notes

指定した Atom を読む一つのテストだけでは、別の開集合での値写像を判定できない。
そこで定義4.1 の局所分裂モデルから値 sort の層と層の射を取り出し、
設定7.1 の理論変更に沿う同定を全ての相対テストで切断の読み取りと比較する。
-/

open CategoryTheory AlgebraicGeometry Opposite
open SHIGURE.Copying SHIGURE.SemanticChanges
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.CopyingTest

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (l : ∀ a, Probe.Labels (r.obj a).lang)
  (X : Scheme.{u}) (U : (Over X)ᵒᵖ)

/-- 設定7.1 の局所分裂実現の射から一つの sort の層の射を取り出す。 -/
def sortSheaf (T : Theory.{u}) (s : T.signature.SortType) :
    CopyingTheory.Models T X ⥤ ZariskiSheaf X where
  obj A := A.obj.carrier s
  map f := f.hom.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 構成14.4 の値 sort の埋め込みは底射の名前対応と可換なので、
引き戻したモデルの値の層は対応する値 sort で元のモデルから取り出せる。 -/
def output : Row.Output (Probe.functor r l) (models r X) (ZariskiSheaf X) where
  read a s := sortSheaf X (r.obj a).lang.P.theory ((r.obj a).lang.embed.val.onSort s)
  square {_ b} f s := congrArg (sortSheaf X (r.obj b).lang.P.theory)
    (congrArg (fun n => n.onSort s) (r.map f).lang.include_values)

/-- 構成14.4 の値の層の同定は、各相対テストで切断を変えない。 -/
private theorem section_eq {A B : ZariskiSheaf X} (p : A = B) (x : A.val.obj U) :
    HEq ((eqToHom p).val.app U x) x := by
  cases p
  rfl

/-- 構成14.4 の係数成分で、値 sort と係数 sort の二度の同定を
係数族の同定の一成分にまとめる。 -/
private theorem scalar_comp {A B : ZariskiSheaf X} {E F : I → ZariskiSheaf X}
    (h : E = F) (i : I) (g : A ⟶ E i) (p : E i = B) (q : B = F i) :
    (g ≫ eqToHom p) ≫ eqToHom q = g ≫ (eqToHom h) i := by
  rw [Category.assoc, eqToHom_trans, CategoryTheory.Functor.eqToHom_proj]

/-- 定義4.1 の相対 Zariski テストで、値の層とその射を切断に移す。 -/
abbrev atTest : ZariskiSheaf X ⥤ Type u :=
  (sheafSections (Scheme.zariskiTopology.over X) (Type u)).obj U

/-- 構成14.4 の値対象を元の層で取り出すと、全テストで同じ実現射の
値部分構造への制限になり、係数層の族への制限も一致する。 -/
def globalMatch : Row.Match (atTest X) (row r l X) (coefficients r X) where
  output := output r l X
  same _ _ := rfl
  square U {A B} f := by
    refine ValueFamily.Hom.ext rfl fun s => heq_of_eq ?_
    ext x
    apply Eq.symm
    apply eq_of_heq
    refine (Values.restrict_apply ((row r l X U).evaluation.functor.map f) s x).trans ?_
    refine ((row r l X U).state_apply f ((r.obj A.base).lang.embed.val.onSort s) x).trans ?_
    exact (section_eq X U ((output r l X).same f.base s B.fiber) _).symm
  coeff _ := rfl
  scalar {A B} f := by
    funext i
    exact scalar_comp X ((coefficients r X).same f.base B.fiber) i
      ((((coefficients r X).read A.base).map f.fiber) i)
      ((output r l X).same f.base ((r.obj A.base).lang.coeff i) B.fiber)
      (congrArg (fun s => B.fiber.obj.carrier ((r.obj B.base).lang.embed.val.onSort s))
        ((r.map f.base).lang.coeff i))

/-- 定理14.5 の複製方式。指定テストでの値と係数層に整合する任意の値表示に対し、
値の層全体で可換な実現射を備えたファイバー間の随伴同値を得る。 -/
def globalTransport (N : I → ZariskiSheaf X) (O : J ⥤ Tested I (atTest X))
    (s : O ⋙ Tested.probe I (atTest X) U = Row.specified (Probe.functor r l) N)
    {a b : J} (e : a ≅ b) :
    ((globalMatch r l X).projection U N O s).Fiber a ≌
      ((globalMatch r l X).projection U N O s).Fiber b :=
  (globalMatch r l X).transport U N O s e

end SHIGURE.Transport.Exact.CopyingTest
