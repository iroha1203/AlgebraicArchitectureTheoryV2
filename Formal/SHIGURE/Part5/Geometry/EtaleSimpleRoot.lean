import Formal.SHIGURE.Part5.Geometry.EtaleLocal
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsSepClosed

/-!
# 補題D.1　単根の持ち上げによる剰余体の分離閉性

## Implementation notes

剰余体上のモニックな分離既約多項式を、次数とモニック性を保って局所環へ持ち上げる。
幾何点の体では分離性から根の存在とそこでの微分の非消滅が従う。
この単根を局所環へ持ち上げて剰余体に戻すことで、有限分離拡大を一つずつ構成せずに
mathlib の `IsSepClosed.of_exists_root` を適用する。
-/

open Polynomial IsLocalRing

namespace SHIGURE.SmallEtale

/-- 補題D.1 の剰余体の分離閉性を示すための一般判定。
局所性と核の条件は幾何点で `local_strictRing` と `ker_toField` から得る。
`h` は本文の étale 近傍への単根の取り込みで、分離閉な体 `Ω` は幾何点の体に対応する。 -/
theorem isSepClosed_residueField_of_simpleRoot {R : Type*} {Ω : Type*} [CommRing R] [IsLocalRing R]
    [Field Ω] [IsSepClosed Ω] (b : R →+* Ω) (hb : RingHom.ker b = maximalIdeal R)
    (h : ∀ (P : R[X]), P.Monic → ∀ (a : Ω), P.eval₂ b a = 0 →
      P.derivative.eval₂ b a ≠ 0 → ∃ r : R, P.eval r = 0 ∧ b r = a) :
    IsSepClosed (ResidueField R) := by
  haveI : IsLocalHom b := by
    constructor
    intro r hr
    rw [← residue_ne_zero_iff_isUnit, Ne, residue_eq_zero_iff, ← hb, RingHom.mem_ker]
    exact hr.ne_zero
  apply IsSepClosed.of_exists_root
  intro p hp hirr hsep
  have hlift : p ∈ Polynomial.lifts (residue R) :=
    (p.lifts_iff_coeff_lifts).mpr fun n => residue_surjective (p.coeff n)
  obtain ⟨P, rfl, _, hP⟩ := lifts_and_degree_eq_and_monic hlift hp
  obtain ⟨a, ha⟩ := IsSepClosed.exists_eval₂_eq_zero (ResidueField.lift b) _
    (degree_pos_of_irreducible hirr).ne' hsep
  have hd := hsep.eval₂_derivative_ne_zero (ResidueField.lift b) ha
  rw [derivative_map, eval₂_map, ResidueField.lift_comp_residue] at hd
  rw [eval₂_map, ResidueField.lift_comp_residue] at ha
  obtain ⟨r, hr, _⟩ := h P hP a ha hd
  exact ⟨residue R r, by rw [eval_map_apply, hr, map_zero]⟩

end SHIGURE.SmallEtale
