import Formal.SHIGURE.Part5.Diagnostics.ImageMaps

/-!
# 構成16.5　細側への各次数の単射性

## Implementation notes

細頂点と退化しない細辺・細面だけで各成分の値を回収する。三項の外は零対象からの写像である。
-/

open CategoryTheory HomologicalComplex
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の ε は頂点で単射。 -/
theorem eps_zero_injective : Function.Injective ((eps m hm).f 0) := by
  intro x y h
  funext v
  obtain ⟨a,rfl⟩ := factor_v_surjective m hm v
  exact (eps_zero m hm x a).symm.trans ((congrFun h a).trans (eps_zero m hm y a))

/-- 構成16.5 の ε は辺で単射。 -/
theorem eps_one_injective : Function.Injective ((eps m hm).f 1) := by
  intro x y h
  funext e
  obtain ⟨a,g⟩ := factor_e_surjective m hm e
  change sendEdge m hm a = some e at g
  have p := (eps_one m hm x a).symm.trans ((congrFun h a).trans (eps_one m hm y a))
  rw [g] at p
  exact p

/-- 構成16.5 の ε は面で単射。 -/
theorem eps_two_injective : Function.Injective ((eps m hm).f 2) := by
  intro x y h
  funext b
  obtain ⟨a,g⟩ := factor_f_surjective m hm b
  change sendFace m a = some b at g
  have p := (eps_two m hm x a).symm.trans ((congrFun h a).trans (eps_two m hm y a))
  rw [g] at p
  exact p

/-- 構成16.5 の各次数単射。定理16.6 の短完全列の左端に使う。 -/
theorem eps_injective (i : ℤ) : Function.Injective ((eps m hm).f i) := by
  by_cases h : i = 0
  · subst i; exact eps_zero_injective m hm
  by_cases k : i = 1
  · subst i; exact eps_one_injective m hm
  by_cases l : i = 2
  · subst i; exact eps_two_injective m hm
  apply (ModuleCat.mono_iff_injective _).mp
  exact (Three.isZero_X _ i h k l).mono _

end SHIGURE.Diagnostic.Image
