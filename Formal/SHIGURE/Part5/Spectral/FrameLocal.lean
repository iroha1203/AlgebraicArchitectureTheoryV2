import Formal.SHIGURE.Part5.Spectral.FrameMatrix

/-!
# 構成D.7・16.31　試験スキームのフレームでの局所多項式

## Implementation notes

任意の射上の基底で定義しておくと、重なりやさらに引き戻した被覆でも
同じ式を使える。フレームが存在する開被覆は指定階数の局所自由性から得る。
全体が自由という条件は用いない。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {B T U : Scheme.{u}} {M : B.Modules} {n : ℕ} (A : End M) (f : T ⟶ B)
  (e : Marked.freeModuleSheaf T n ≅ (Scheme.Modules.pullback f).obj M)

/-- 構成D.7 の自己射を第6章のフレームで表示する。 -/
def inFrame : End (Marked.freeModuleSheaf T n) :=
  e.hom ≫ (Scheme.Modules.pullback f).map A ≫ e.inv

/-- 構成D.7 の指定フレーム表示は、引き戻した自己射を基底同型で移したもの。 -/
theorem inFrame_eq : inFrame A f e = e.hom ≫ (Scheme.Modules.pullback f).map A ≫ e.inv := rfl

/-- 構成16.31 の各フレームでの特性多項式。 -/
def frameChar := freeChar T n (inFrame A f e)

/-- 構成D.7 の局所多項式を行列の特性多項式として読む。 -/
theorem frameChar_eq : frameChar A f e = (mat T n (inFrame A f e)).charpoly := rfl

/-- 構成D.7 の局所多項式に用いる開被覆の存在。第6章の指定階数の局所自由性を用いる。 -/
theorem exists_frame_cover (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n) :
    ∃ 𝒰 : Scheme.OpenCover.{u} B, ∀ i,
      Nonempty (Marked.freeModuleSheaf (𝒰.X i) n ≅ (Scheme.Modules.pullback (𝒰.f i)).obj M) := by
  choose V g hg hx w using exists_module_frame M n hM
  exact ⟨Scheme.Cover.mkOfCovers B V g (fun x => ⟨x, hx x⟩) hg, w⟩

end SHIGURE.Diagnostic.Spectral
