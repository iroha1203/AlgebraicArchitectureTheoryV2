import Formal.SHIGURE.Part5.Transport.ModeTensorWriting
import Formal.SHIGURE.Part5.Transport.ModeTransport

/-!
# 定理14.5　テンソル Law モデルの完全輸送

## Implementation notes

テンソル式は係数代数での線形写像の等式として課し、同じ底に書かれた
正の必須式も実際の構造で検査する。二つの検査を通った実現の間の
全ての線形構造保存射を含めて名前変更と比較する。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest

variable {k : Type u} [CommRing k] {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, Equations k (r.obj a).lang.P.signature)
  (d : PresentationData r L) (R : CommAlgCat.{u} k)

/-- 許可された対応は第7章の解釈の条件を満たす。 -/
theorem permitted (W : PresentationData r L) : Permitted r L :=
  fun f i => W.derives f i

/-- 第7章の全モデルと射を固定係数で引き戻す。 -/
abbrev tensorModels := (theories r L (permitted r L d)).op ⋙ (tensorRows k).row R

/-- 底の正の必須 Law を満たすテンソルモデルの充満部分圏。 -/
def valid (a : J) : ObjectProperty (Models (L a).presentation R) :=
  fun A => (r.obj a).lang.P.theory.Holds (TensorTerm.nativeStructure A.obj)

/-- 理論変更とテスト構造の読み取りが交換する。 -/
theorem compare_read {a b : J} (f : a ⟶ b) :
    ((tensorModels r L d R).map f.op).toFunctor ⋙ tensorRead (L a).presentation R =
      tensorRead (L b).presentation R ⋙ Exact.restrict (r.map f).lang.names :=
  square (P := (L a).presentation) (Q := (L b).presentation)
    (r.map f).lang.names (named r L (permitted r L d) f) rfl R

/-- 原始対応の正の Law の導出により、引き戻した構造でもそれらが成立する。 -/
def pull {a b : J} (f : a ⟶ b) :
    (valid r L R b).FullSubcategory ⥤ (valid r L R a).FullSubcategory :=
  (valid r L R a).lift ((valid r L R b).ι ⋙ ((tensorModels r L d R).map f.op).toFunctor) (by
    intro A
    let B : Model (r.obj b).lang.P.theory := ⟨TensorTerm.nativeStructure A.obj.obj,A.property⟩
    refine Eq.mpr (congrArg (r.obj a).lang.P.theory.Holds
      (Functor.congr_obj (compare_read r L d R f) A.obj)) ?_
    exact (reduct (r.map f).lang B).property)

/-- 棄却されるのは対象だけであり、同じ射で比較できる。 -/
private theorem compare {X Y : Type*} [Category* X] [Category* Y] (P : ObjectProperty Y)
    {F G : X ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have lift_eq {H K : X ⥤ Y} (e : H = K) (hh : ∀ x, P (H.obj x)) (hk : ∀ x, P (K.obj x)) :
      P.lift H hh = P.lift K hk := by subst K; rfl
  exact lift_eq h (fun x => (F.obj x).property) (fun x => (G.obj x).property)

/-- 許可圏上の正の式とテンソル式の同時モデル。 -/
def models : Jᵒᵖ ⥤ Cat where
  obj a := Cat.of (valid r L R a.unop).FullSubcategory
  map f := (pull r L d R f.unop).toCatHom
  map_id a := by
    apply Cat.ext
    apply compare (valid r L R a.unop)
    exact congrArg (fun F => (valid r L R a.unop).ι ⋙ F.toFunctor)
      ((tensorModels r L d R).map_id a)
  map_comp {a b c} f g := by
    apply Cat.ext
    apply compare (valid r L R c.unop)
    exact congrArg (fun F => (valid r L R a.unop).ι ⋙ F.toFunctor)
      ((tensorModels r L d R).map_comp f g)

/-- 許可されたテンソルの原始対応と評価の整合。 -/
def row : Row r (models r L d R) where
  read a := (valid r L R a).ι ⋙ tensorRead (L a).presentation R
  holds _ A := A.property
  square {_ b} f := congrArg (fun F => (valid r L R b).ι ⋙ F) (compare_read r L d R f)

/-- 指定事実を伴うテンソル実現の随伴同値。 -/
def transport {a b : J} (e : a ≅ b) :
    (row r L d R).projection.Fiber a ≌ (row r L d R).projection.Fiber b :=
  (row r L d R).transport e

/-- 輸送したモデルは底の正の必須式と係数代数上の必須テンソル式をともに満たす。 -/
theorem laws (A : (row r L d R).Object) {b : J} (e : A.data.obj.base ≅ b) :
    let B := ((row r L d R).canonical A e).obj.fiber
    (r.obj b).lang.P.theory.Holds (TensorTerm.nativeStructure B.obj.obj) ∧
      ∀ i, (((L b).law i).mapScalars (algebraMap k R)).holds B.obj.obj :=
  ⟨((row r L d R).canonical A e).obj.fiber.property,
    ((row r L d R).canonical A e).obj.fiber.obj.property⟩

end SHIGURE.Transport.Exact.TensorTest
