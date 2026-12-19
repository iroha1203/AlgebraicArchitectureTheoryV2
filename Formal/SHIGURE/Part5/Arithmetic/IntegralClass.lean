import Formal.SHIGURE.Part5.Arithmetic.IntegralSat
import Formal.SHIGURE.Part5.Arithmetic.IntegralTorsion

/-!
# 定理C.7　飽和微分像からねじれ群への全射

## Implementation notes

実元の整数代表を回収する写像を閉元へ制限し、その類を取る。整数係数で零となる条件と実係数で零となる条件を区別して核と像を計算する。
-/

open CategoryTheory Module
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    {I J : Type*} [Fintype I] [Fintype J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    {K : Type*} (c : Basis K ℤ (C.X (n+1)))

/-- 定理C.7 で飽和微分像から得る整数コサイクル。次の整数基底 c が閉性の証明に必要。 -/
def saturatedCycle : saturatedImage C n i j →ₗ[ℤ] LinearMap.ker (C.d n (n+1)).hom :=
  ((integralRepresentative C n i j b).codRestrict (LinearMap.ker (C.d n (n+1)).hom)
    (fun x => integralRepresentative_closed C n i j k b c x)).toAddMonoidHom.toIntLinearMap

omit [Fintype J] in
/-- 定理C.7 で回収されたコサイクルの埋め込みの計算。 -/
theorem embed_saturatedCycle (x : saturatedImage C n i j) :
    embed C n j (saturatedCycle C n i j k b c x).val = x.val :=
  embed_integralRepresentative C n i j b x

/-- 定理C.7 の飽和微分像からねじれ群への写像。隣接二項の有限基底からねじれ性を得る。 -/
def torsionClass : saturatedImage C n i j →ₗ[ℤ] Submodule.torsion ℤ (C.homology n) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => ⟨classOf C n (saturatedCycle C n i j k b c x), by
      apply (embed_mem_range_iff_torsion C n i j a b (saturatedCycle C n i j k b c x)).mp
      rw [embed_saturatedCycle]
      exact x.property.2⟩
    map_zero' := by
      apply Subtype.ext
      change classOf C n (saturatedCycle C n i j k b c 0) = 0
      rw [map_zero, map_zero]
    map_add' := by
      intro x y
      apply Subtype.ext
      change classOf C n (saturatedCycle C n i j k b c (x+y)) = _
      rw [map_add, map_add]
      rfl }

/-- 定理C.7 のねじれ群への写像は元のコホモロジー類で計算できる。 -/
theorem torsionClass_val (x : saturatedImage C n i j) :
    (torsionClass C n i j k a b c x).val = classOf C n (saturatedCycle C n i j k b c x) := rfl

/-- 定理C.7 の飽和微分像の元が零類に写る条件は元の整数微分像への所属。 -/
theorem torsionClass_eq_zero (x : saturatedImage C n i j) :
    torsionClass C n i j k a b c x = 0 ↔
      x.val ∈ (integralLattice C (n-1) i).map ((realD C (n-1) n i j).restrictScalars ℤ) := by
  rw [← Subtype.val_inj, torsionClass_val, Submodule.coe_zero,
    ← embed_mem_image_iff_class_zero C n i j b, embed_saturatedCycle]

/-- 定理C.7。全てのねじれ類が飽和微分像の元から得られる。 -/
theorem torsionClass_surjective : Function.Surjective (torsionClass C n i j k a b c) := by
  rintro ⟨u, hu⟩
  obtain ⟨z, rfl⟩ := classOf_surjective C n u
  let x : saturatedImage C n i j :=
    ⟨embed C n j z.val, ⟨⟨z.val, rfl⟩, (embed_mem_range_iff_torsion C n i j a b z).mpr hu⟩⟩
  have he : saturatedCycle C n i j k b c x = z :=
    Subtype.ext (embed_injective C n j b (embed_saturatedCycle C n i j k b c x))
  refine ⟨x, Subtype.ext ?_⟩
  rw [torsionClass_val, he]

end SHIGURE.IntegerRegulator
