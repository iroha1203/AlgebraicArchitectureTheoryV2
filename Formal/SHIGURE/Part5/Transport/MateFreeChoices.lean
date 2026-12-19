import Formal.SHIGURE.Part5.Transport.MateFreeSquare
import Formal.SHIGURE.Part5.Transport.MateCanonical

/-!
# 例15.2a　自由対象と係数変更の選び方

## Implementation notes

加群と単位的結合代数ではモデルを ModuleCat と AlgCat で直接表す。構成14.6b の自由対象を同じ忘却に対して別に選んだとき、命題14.6c の標準比較と例15.2a の比較がどう移るかを、定理15.2 の取り替えの式により示す。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

open Multilinear.Mixed

/-- 例15.2a。解釈による二つの自由関手と二つの係数変更の選択を取り替えても、
同じ制限を右随伴に持つならば、標準同型を介してテンソル代数の比較を得る。 -/
theorem alpha_choice
    {P : ModuleCat.{u} R ⥤ ModuleCat.{u} S} {T : AlgCat.{u} R ⥤ AlgCat.{u} S}
    {Q : ModuleCat.{u} R ⥤ AlgCat.{u} R} {L : ModuleCat.{u} S ⥤ AlgCat.{u} S}
    (p : P ⊣ ModuleCat.restrictScalars b) (t : T ⊣ restrict b)
    (q : Q ⊣ underlying R) (l : L ⊣ underlying S) :
    (𝟙 (ModuleCat.restrictScalars b) ◫ (canonical q (adj R) rfl).hom) ≫ alpha b =
      generated p t (canonical (q.comp t) (p.comp l) (square b)) ≫
        ((canonical l (adj S) rfl).hom ◫ 𝟙 (restrict b)) := by
  change (eqToHom (rfl : ModuleCat.restrictScalars.{u} b = _) ◫ _) ≫
      generated (ModuleCat.extendRestrictScalarsAdj b) (changeAdj b)
        (canonical ((adj R).comp (changeAdj b))
          ((ModuleCat.extendRestrictScalarsAdj b).comp (adj S)) (square b)) =
    _ ≫ (_ ◫ eqToHom (rfl : restrict b = _))
  exact canonical_change p t (ModuleCat.extendRestrictScalarsAdj b) (changeAdj b)
    q l (adj R) (adj S) rfl rfl rfl rfl (square b) (square b)

/-- 構成14.6b の同じ忘却関手の任意の左随伴から、例15.2a のテンソル代数への
標準同型は指定された生成元を次数一に送る。 -/
theorem chosen_generator {Q : ModuleCat.{u} R ⥤ AlgCat.{u} R} (q : Q ⊣ underlying R)
    (M : ModuleCat.{u} R) (x : M) :
    (canonical q (adj R) rfl).hom.app M (q.unit.app M x) = TensorAlgebra.ι R x := by
  have e := canonical_unit q (adj R) rfl M
  rw [eqToHom_refl, Category.comp_id] at e
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

end SHIGURE.Transport.Beck.Free
