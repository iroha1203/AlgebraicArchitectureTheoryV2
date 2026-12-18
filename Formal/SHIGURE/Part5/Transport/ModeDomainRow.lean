import Formal.SHIGURE.Part5.Transport.ModeDomainTheory
import Formal.SHIGURE.Part5.Transport.ModeTransport

/-!
# 定理14.5　指定部分加群付きテンソル図式の完全輸送

## Implementation notes

担体の線形写像が関係と定義域の部分加群を保ち、その上の部分値と可換に
なる図式の圏を使う。充満部分圏の等式を包含後に調べることで Law の
証明に依存せず、後続射として非可逆な線形写像も残す。
-/

open CategoryTheory Opposite
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, TensorTest.Equations k (core (r.obj a).lang.P.signature))
  (d : PresentationData r L)

/-- 充満部分圏への関手の等式を、性質の証明を忘れて確認する。 -/
private theorem compare {X Y : Type*} [Category* X] [Category* Y] (P : ObjectProperty Y)
    {F G : X ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have lift_eq {H K : X ⥤ Y} (e : H = K) (hh : ∀ x, P (H.obj x)) (hk : ∀ x, P (K.obj x)) :
      P.lift H hh = P.lift K hk := by subst K; rfl
  exact lift_eq h (fun x => (F.obj x).property) (fun x => (G.obj x).property)

/-- 指定定義域付きの全モデルを許可圏上に並べる。 -/
def models : Jᵒᵖ ⥤ Cat where
  obj a := Cat.of (valid r L a.unop).FullSubcategory
  map f := (pull r L d f.unop).toCatHom
  map_id a := by
    apply Cat.ext
    apply compare (valid r L a.unop)
    change (valid r L a.unop).ι ⋙ domainPullback (ofNames (r.map (𝟙 a.unop)).lang.names) =
      (valid r L a.unop).ι
    rw [r.map_id]
    exact congrArg (fun F => (valid r L a.unop).ι ⋙ F) pull_id
  map_comp {a b c} f g := by
    apply Cat.ext
    apply compare (valid r L c.unop)
    change (valid r L a.unop).ι ⋙ domainPullback (ofNames (r.map (g.unop ≫ f.unop)).lang.names) =
      (valid r L a.unop).ι ⋙ domainPullback (ofNames (r.map f.unop).lang.names) ⋙
        domainPullback (ofNames (r.map g.unop).lang.names)
    rw [r.map_comp,pull_comp]
    rfl

/-- 部分操作の定義域とグラフを含む原始評価を読む。 -/
def row : Row r (models r L d) where
  read a := (valid r L a).ι ⋙ tensorDomainRead k _
  holds _ A := A.property.1
  square {_ b} f := congrArg (fun F => (valid r L b).ι ⋙ F)
    (square (r.map f).lang.names (total (r.map f).lang.names))

/-- 指定した関係と定義域を含むモデルの完全輸送。 -/
def transport {a b : J} (e : a ≅ b) :
    (row r L d).projection.Fiber a ≌ (row r L d).projection.Fiber b :=
  (row r L d).transport e

/-- 輸送先の全必須式は実際の図式で成立する。 -/
theorem laws (A : (row r L d).Object) {b : J} (e : A.data.obj.base ≅ b) :
    valid r L b ((row r L d).canonical A e).obj.fiber.obj :=
  ((row r L d).canonical A e).obj.fiber.property

end SHIGURE.Transport.Exact.DomainTest
