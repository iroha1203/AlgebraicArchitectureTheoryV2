import Formal.SHIGURE.Part5.Transport.GlobalTransport
import Formal.SHIGURE.Part5.Transport.CoordinateTransport

/-!
# 構成14.4　層全体の値表示にも依存してよい座標選択

## Implementation notes

同じ指定テストの実現でも層全体の表示は異なり得る。各表示で選んだ座標を
その対象だけで使用する。既存の座標選択の族への拡張には恒等同型を使い、
実際に参照する成分が与えられた座標に等しいことを確認する。
-/

open CategoryTheory Opposite
universe u v w j h c d z
noncomputable section
namespace SHIGURE.Transport.Exact.Row.Match

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} {T : Type z}
  {C : Type c} [Category.{d} C]
  {F : T → C ⥤ Type u} {D : T → Row r M} {G : Carrier M (I → C)}
  (A : Match F D G) (t : T) (N : I → C)
  (O : J ⥤ Tested I F) (s : O ⋙ Tested.probe I F t = specified r N)
  {a b : J} (e : a ≅ b)

/-- 座標変更を行う元の固定係数付き実現。 -/
abbrev original (X : (A.projection t N O s).Fiber a) : ((D t).fixedProjection G N).Fiber a :=
  ⟨X.val.obj,X.property⟩

/-- 値表示を含む対象ごとに指定する座標。 -/
abbrev Choices := ∀ X : (A.projection t N O s).Fiber a,
  (D t).FixedCoordinates G b ((D t).renamed G N e (A.original t N O s X))

variable (c : A.Choices t N O s e)

/-- 一対象での指定を座標の族に拡張する。 -/
def extend (X : (A.projection t N O s).Fiber a) : (D t).Changes G N e := by
  classical
  intro Y
  by_cases h : A.original t N O s X = Y
  · exact h ▸ c X
  · exact ⟨(D t).unchanged _,rfl,(G.read b).map_id _⟩

/-- 参照する対象では指定した座標をそのまま用いる。 -/
theorem extend_at (X : (A.projection t N O s).Fiber a) :
    A.extend t N O s e c X (A.original t N O s X) = c X := by
  simp [extend]

/-- 値表示ごとに指定した座標で持ち上げる。 -/
def varying : FiberLift (A.projection t N O s) e :=
  let L (X) := A.chosen t N O s e (A.extend t N O s e c X)
  { obj := fun X => (L X).obj X
    iso := fun X => (L X).iso X
    over := fun X => (L X).over X }

/-- 標準の座標との間の自然同型。 -/
def comparison :
    (A.standard t N O s e).functor ≅ (A.varying t N O s e c).functor :=
  (A.standard t N O s e).compareIso (A.varying t N O s e c)

/-- 順逆の表示ごとに異なる座標を使った随伴同値。 -/
def equivalence (z : A.Choices t N O s e.symm) :
    (A.projection t N O s).Fiber a ≌ (A.projection t N O s).Fiber b :=
  (A.varying t N O s e c).equivalence (A.varying t N O s e.symm z)

end SHIGURE.Transport.Exact.Row.Match
