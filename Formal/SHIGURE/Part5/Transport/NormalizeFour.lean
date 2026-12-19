import Formal.SHIGURE.Part5.Transport.Normalize
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Function

/-!
# 例15.5　四点と二点

## Implementation notes

例14.8と同じく、恒等操作だけを持つ系を観測先の上の圏で表す。観測先を単元集合とし、
定数観測を対象に含める。始域の番号 i を xᵢ、終域の番号をそのまま本文の数字と読む。
像を別の二点型で置き換えると制限前の射との対応が見えにくいため、元の集合の部分集合を使い、
定理15.4の Karoubi 同型から状態写像の全単射を取り出す。
-/

open CategoryTheory CategoryTheory.Idempotents

noncomputable section
namespace SHIGURE.Transport.Normalization.Four

/-- 例15.5の恒等操作と定数観測を持つ四点の系。 -/
abbrev system : Over Unit := Over.mk (show Fin 4 ⟶ Unit from fun _ => ())

/-- 例15.5の意味射の状態成分を、表の行番号で計算する。 -/
abbrev state (f : system ⟶ system) : Fin 4 → Fin 4 := f.left

/-- 例15.5の系の任意の意味射は恒等操作と可換で、唯一の観測値を保つ。 -/
theorem preserves (f : system ⟶ system) (x : Fin 4) :
    state f (state (𝟙 system) x) = state (𝟙 system) (state f x) ∧
    system.hom (state f x) = system.hom x ∧ system.hom x = () :=
  ⟨rfl, congrFun (Over.w f) x, rfl⟩

/-- 例15.5の表の第2列と、その各値の行番号から作る同型。 -/
def alpha : system ≅ system :=
  Over.isoMk (show Fin 4 ≅ Fin 4 from
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], funext (by decide), funext (by decide)⟩) rfl

/-- 例15.5の終域で隣り合う二点を偶数番の点にまとめる射。 -/
def d : system ⟶ system := Over.homMk (show Fin 4 → Fin 4 from ![0, 0, 2, 2]) rfl

/-- 例15.5の正規化は二つの代表元を固定するため冪等である。 -/
theorem d_idem : d ≫ d = d :=
  Over.OverMorphism.ext (funext (show ∀ x, state d (state d x) = state d x by decide))

/-- 例15.5の全行。各項は α、d、定理15.4の β と e の順で記す。 -/
theorem table : ∀ x : Fin 4,
    (state alpha.hom x, state d x, state (beta alpha d) x, state (induced alpha d) x) =
      (![(1, 0, 0, 2), (3, 0, 2, 3), (0, 2, 0, 2), (2, 2, 2, 3)] :
        Fin 4 → Fin 4 × Fin 4 × Fin 4 × Fin 4) x := by decide

/-- 例15.5の表で計算した共役 e は定理15.4によって冪等である。 -/
theorem induced_idempotent : induced alpha d ≫ induced alpha d = induced alpha d :=
  induced_idem alpha d d_idem

/-- 例15.5では x₀ と x₂ の値が一致する。 -/
theorem beta_not_injective : ¬ Function.Injective (state (beta alpha d)) :=
  fun h => (by decide : (0 : Fin 4) ≠ 2) (h (a₁ := 0) (a₂ := 2) rfl)

/-- 例15.5で始域と終域の各冪等射が取る値を列挙する。 -/
theorem ranges :
    Set.range (state (induced alpha d)) = {2, 3} ∧
    Set.range (state d) = {0, 2} := by
  constructor <;> apply Set.ext <;> simp only [Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff] <;> decide

/-- 例15.5に使う補題。観測先を固定した Karoubi 同型は実際の状態の像を全単射で結ぶ。 -/
theorem bijOn_range {T : Type} {P Q : Karoubi (Over T)} (i : P ≅ Q) :
    Set.BijOn i.hom.f.left (Set.range P.p.left) (Set.range Q.p.left) := by
  refine Set.InvOn.bijOn (f' := i.inv.f.left) ⟨?_, ?_⟩ ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact congrArg (fun f : P ⟶ P => f.f.left x) (by
      show 𝟙 P ≫ i.hom ≫ i.inv = 𝟙 P
      rw [i.hom_inv_id, Category.id_comp])
  · rintro _ ⟨y, rfl⟩
    exact congrArg (fun f : Q ⟶ Q => f.f.left y) (by
      show 𝟙 Q ≫ i.inv ≫ i.hom = 𝟙 Q
      rw [i.inv_hom_id, Category.id_comp])
  · exact fun x _ => ⟨_, congrArg (fun f : P.X ⟶ Q.X => f.left x) (Karoubi.comp_p i.hom)⟩
  · exact fun y _ => ⟨_, congrArg (fun f : Q.X ⟶ P.X => f.left y) (Karoubi.comp_p i.inv)⟩

/-- 例15.5の β を e と d の実際の像に制限すると全単射になる。 -/
theorem beta_bijOn :
    Set.BijOn (state (beta alpha d)) {2, 3} {0, 2} := by
  rw [← ranges.1, ← ranges.2]
  exact bijOn_range (imageIso alpha d d_idem)

end SHIGURE.Transport.Normalization.Four
