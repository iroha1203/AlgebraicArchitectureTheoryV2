import Formal.SHIGURE.Part5.Transport.MateFormula

/-!
# 定理15.2　完全輸送における逆自然変換

## Implementation notes

単位と余単位の可逆性から成分ごとに逆を作る。上下の辺には同値性を仮定せず、完全な四辺の場合を含む。
-/

open CategoryTheory
open CategoryTheory.Functor

noncomputable section
namespace SHIGURE.Transport.Beck

variable {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
  {P : A ⥤ B} {R : B ⥤ A} {T : C ⥤ E} {U : E ⥤ C} {Q : A ⥤ C} {S : B ⥤ E}
  (p : P ⊣ R) (t : T ⊣ U)

/-- 左の余単位と右の単位が可逆な場合の比較。 -/
theorem generated_isIso [IsIso p.counit] [IsIso t.unit] (σ : Q ⋙ T ≅ P ⋙ S) :
    IsIso (generated p t σ) := by
  letI : ∀ X, IsIso ((generated p t σ).app X) := by
    intro X
    rw [generated_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- 縦に同値を持つ正方形の生成された自然同型。 -/
def iso (e : A ≌ B) (f : C ≌ E) (σ : Q ⋙ f.functor ≅ e.functor ⋙ S) :
    direct e.inverse Q ≅ via S f.inverse :=
  letI : IsIso e.toAdjunction.counit := inferInstanceAs (IsIso e.counitIso.hom)
  letI : IsIso f.toAdjunction.unit := inferInstanceAs (IsIso f.unitIso.hom)
  letI := generated_isIso e.toAdjunction f.toAdjunction σ
  asIso (generated e.toAdjunction f.toAdjunction σ)

/-- 同型の順方向は生成比較そのもの。 -/
theorem iso_hom (e : A ≌ B) (f : C ≌ E) (σ : Q ⋙ f.functor ≅ e.functor ⋙ S) :
    (iso e f σ).hom = generated e.toAdjunction f.toAdjunction σ := rfl

end SHIGURE.Transport.Beck
