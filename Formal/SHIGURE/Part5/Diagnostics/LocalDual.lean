import Formal.SHIGURE.Part5.Diagnostics.LocalMiddle
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# 定理16.6　三項の一次ホモロジーと双対三項の一次コホモロジー

## Implementation notes

§16.3 の退化部分と各頂点ファイバーに共通する有理係数の三項を扱う。
定理16.6 の証明第2段階では同じ閉元への評価が必要なため、次元比較では評価式を特定できない。
閉汎関数を核に制限し、微分像の零化空間と商の双対を Mathlib の同型で結ぶ。
汎関数の延長は全射性の証明にだけ使う。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module ℚ X] [Module ℚ Y] [Module ℚ Z]
  (f : X →ₗ[ℚ] Y) (g : Y →ₗ[ℚ] Z) (h : g.comp f = 0)

include h in
/-- 定理16.6 の双対三項の複体条件を元の三項の複体条件から導く。 -/
theorem dual_relation : f.dualMap.comp g.dualMap = 0 := by
  rw [LinearMap.dualMap_comp_dualMap, h]
  exact LinearMap.ext fun z => LinearMap.ext fun _ => map_zero z

/-- 定理16.6 の評価同型のため、閉汎関数を閉元に制限する。
複体条件で閉元となる微分像上の消滅は、汎関数の閉性から従う。 -/
private def restrictCycles : LinearMap.ker f.dualMap →ₗ[ℚ]
    (LinearMap.range (toClosed f g h)).dualAnnihilator :=
  ((LinearMap.ker g).dualRestrict.comp (LinearMap.ker f.dualMap).subtype).codRestrict _
    fun z => by
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp z.property) x

/-- 定理16.6 の評価同型の全射性。体 ℚ 上で核から延長すれば、
微分像を零化するという条件はそのまま延長の閉性を与える。 -/
private theorem restrictCycles_surjective : Function.Surjective (restrictCycles f g h) := by
  intro φ
  obtain ⟨z, hz⟩ := Subspace.dualRestrict_surjective (W := LinearMap.ker g) φ.val
  refine ⟨⟨z, LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_)⟩, Subtype.ext hz⟩
  change (LinearMap.ker g).dualRestrict z (toClosed f g h x) = 0
  rw [hz]
  exact (Submodule.mem_dualAnnihilator _).mp φ.property _ (LinearMap.mem_range_self _ x)

/-- 定理16.6 の評価同型の核計算。体上では核を零化する汎関数が双対射の像となり、
複体条件によりその像を閉汎関数の中に取れる。 -/
private theorem range_eq_ker_restrictCycles :
    LinearMap.range (toClosed g.dualMap f.dualMap (dual_relation f g h)) =
      LinearMap.ker (restrictCycles f g h) := by
  apply Submodule.ext
  intro z
  calc
    _ ↔ z.val ∈ LinearMap.range g.dualMap :=
      ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
    _ ↔ z.val ∈ (LinearMap.ker g).dualAnnihilator := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    _ ↔ _ := by
      rw [LinearMap.mem_ker]
      exact ⟨fun hz => Subtype.ext hz, fun hz => congrArg Subtype.val hz⟩

/-- 定理16.6 の証明第2段階の双対同型。有理係数の三項の複体条件だけで
双対三項の中央の商を元の中央の商の双対に同定する。 -/
def equivDual : Middle g.dualMap f.dualMap (dual_relation f g h) ≃ₗ[ℚ]
    Module.Dual ℚ (Middle f g h) :=
  Submodule.quotEquivOfEq _ _ (range_eq_ker_restrictCycles f g h) ≪≫ₗ
    (restrictCycles f g h).quotKerEquivOfSurjective (restrictCycles_surjective f g h) ≪≫ₗ
    (LinearMap.range (toClosed f g h)).dualQuotEquivDualAnnihilator.symm

/-- 定理16.6 の同じ閉元への評価式。複体条件の下で閉汎関数と閉元の
任意の代表に対し、両方の類を通じて値が決まる。 -/
theorem equivDual_cls (z : LinearMap.ker f.dualMap) (v : LinearMap.ker g) :
    equivDual f g h (cls g.dualMap f.dualMap (dual_relation f g h) z) (cls f g h v) =
      z.val v.val := rfl

end SHIGURE.Diagnostic.Image
