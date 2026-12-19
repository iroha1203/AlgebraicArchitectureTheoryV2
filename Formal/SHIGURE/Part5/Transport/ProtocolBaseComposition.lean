import Formal.SHIGURE.Part5.Transport.ProtocolBaseCompare
import Formal.SHIGURE.Part5.Transport.ProtocolBaseSquare

/-!
# 構成14.10b　係数変更の恒等と合成

## Implementation notes

係数変更を二度行った点の写像を合成し、同じ合成関手で状態図式を運ぶ。
各標準比較には元の点での条件だけを残す。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

variable {E : Type v} [Category.{w} E] {N : E ⥤ Type m} (G : D ⥤ E) (θ : Q ⟶ G ⋙ N)

/-- 二段の係数変更に伴う印の写像。 -/
def twice : P ⟶ (F ⋙ G) ⋙ N := η ≫ Functor.whiskerLeft F θ

/-- 二段の印の計算。 -/
theorem twice_apply (A : C) (x : P.obj A) : (twice F η G θ).app A x =
    θ.app (F.obj A) (η.app A x) := rfl

/-- 各節と全ての比較をそのまま送る恒等作用。 -/
theorem one_id (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    one (𝟭 C) (𝟙 P : P ⟶ 𝟭 C ⋙ P) O = 𝟭 _ := rfl

/-- 二段の作用は各節と全ての比較で合成関手の作用と一致する。 -/
theorem one_comp (O : Paths V ⥤ C) : one F η O ⋙ one G θ (O ⋙ F) =
    one (F ⋙ G) (twice F η G θ) O := rfl

/-- 補助記録とその比較への作用も恒等。 -/
theorem raw_id (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    raw (𝟭 C) (𝟙 P : P ⟶ 𝟭 C ⋙ P) O = 𝟭 _ := Tree.map_id _

/-- 補助記録とその比較への作用も合成。 -/
theorem raw_comp (O : Paths V ⥤ C) :
    raw F η O ⋙ raw G θ (O ⋙ F) = raw (F ⋙ G) (twice F η G θ) O :=
  Tree.map_comp (one F η O) (one G θ (O ⋙ F))

/-- 恒等規則の全パラメータの二段の作用。 -/
theorem initial_comp (s : Start O P) :
    initial G θ (initial F η s) = initial (F ⋙ G) (twice F η G θ) s := rfl

/-- 観測対象の各部分集合の保存も合成できる。 -/
theorem region_comp (A : C) {I : Set (P.obj A)} {J : Set (Q.obj (F.obj A))}
    {K : Set (N.obj (G.obj (F.obj A)))} (h : Set.MapsTo (η.app A) I J)
    (h' : Set.MapsTo (θ.app (F.obj A)) J K) :
    Set.MapsTo ((twice F η G θ).app A) I K := fun _ hx => h' (h hx)

end SHIGURE.Transport.Execution.Marked.Change
