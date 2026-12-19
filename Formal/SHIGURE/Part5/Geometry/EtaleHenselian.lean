import Formal.SHIGURE.Part5.Geometry.EtaleStrict
import Mathlib.RingTheory.Henselian

/-!
# 補題D.1　厳密局所環の Hensel 性

## Implementation notes

局所環の極大イデアルを剰余写像の核で比較する代わりに、
幾何点への写像の核として使う。剰余体から幾何点の体への拡大を選ばずに
mathlib の Hensel 局所環の条件を示せる。
-/

open CategoryTheory AlgebraicGeometry Polynomial
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の étale 近傍の余極限は Hensel 局所環である。
単根の持ち上げは `strict_simple`、局所性は `local_strictRing` から得る。 -/
theorem henselian_strictRing : HenselianLocalRing (strictRing x) where
  is_henselian P hP r hr hd := by
    rw [← ker_toField x, RingHom.mem_ker] at hr
    rw [unit_iff x] at hd
    rw [← eval₂_at_apply] at hr hd
    obtain ⟨a, ha, he⟩ := strict_simple x P hP (toField x r) hr hd
    refine ⟨a, ha, ?_⟩
    rw [← ker_toField x, RingHom.mem_ker, map_sub, he, sub_self]

end SHIGURE.SmallEtale
