import Formal.SHIGURE.Part5.Numbering.NumberTwoValues
import Formal.SHIGURE.Part5.Numbering.NumberDegree
import Formal.SHIGURE.Part5.Numbering.NumberEtale
import Formal.SHIGURE.Part5.Numbering.NumberMonodromy

/-!
# 例D.10・定理16.32　二根の交換と幾何の標数

## Implementation notes

切断がないことは付値で独立に検証した。固定点定理により一つの根を動かす群要素が存在し、
二根しかないことから同じ要素が交換を行う。幾何の標数が 2 のときは逆に、一点の有限 étale
ファイバーなら同型となることから étale 性を排除する。診断係数はこの議論に現れない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat
variable (k : Type u) [Field k]
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of (LaurentPolynomial k)))
local notation "q₂" => FiniteRoot.projection (radical (parameter k))

/-- 例D.10 の平方根の被覆は、体の標数が 2 と異なるとき二根を持つ。 -/
theorem card_radical_at (h2 : (2 : k) ≠ 0) : Nat.card (Fiber x q₂) = 2 := by
  have h := card_fiber_radical (Spec.preimage x).hom h2
  rwa [show Spec.map (ofHom (Spec.preimage x).hom) = x from Spec.map_preimage x] at h

/-- 例D.10 の二根を命題D.9 の番号付けに渡す列挙と、関数を二座標で読む全単射。 -/
theorem nonempty_radical_order (h2 : (2 : k) ≠ 0) :
    Nonempty (Fin 2 ≃ Fiber x q₂) ∧ Nonempty (Bool ≃ Fiber x q₂) := by
  have h := card_radical_at k x h2
  letI := Nat.finite_of_card_ne_zero (h ▸ two_ne_zero : Nat.card (Fiber x q₂) ≠ 0)
  let d := (Finite.equivFinOfCardEq h).symm
  exact ⟨⟨d⟩, ⟨(Finite.equivFinOfCardEq (α := Bool) (by simp)).trans d⟩⟩

/-- 例D.10 の交換モノドロミー。体の標数条件で有限 étale になり、基底の連結性は
Laurent 多項式環の整域性で解消する。二つの列挙は `nonempty_radical_order` から選べる。 -/
theorem monodromy_radical (h2 : (2 : k) ≠ 0) (n : ℕ) (e : Fin n ≃ Fiber x q₂)
    (d : Bool ≃ Fiber x q₂) :
    letI := (radical_finite_surjective (parameter k)).1
    letI := etale_radical_parameter k h2
    ∃ γ : group q₂ n x e, ∀ j, monodromy q₂ n x e γ (d j) = d (!j) := by
  letI := (radical_finite_surjective (parameter k)).1
  letI := etale_radical_parameter k h2
  have h : ¬ ∀ γ : group q₂ n x e, monodromy q₂ n x e γ (d false) = d false := by
    intro hf
    obtain ⟨s, _⟩ := (mem_range_evaluate q₂ n x e (d false)).mpr hf
    exact (section_test k).2.false s
  obtain ⟨γ, hγ⟩ := not_forall.mp h
  let m := monodromy q₂ n x e γ
  have flip : m (d false) = d true := by
    obtain ⟨j, hj⟩ := d.surjective (m (d false))
    cases j
    · exact (hγ hj.symm).elim
    · exact hj.symm
  refine ⟨γ, fun j => ?_⟩
  cases j
  · exact flip
  · obtain ⟨j, hj⟩ := d.surjective (m (d true))
    cases j
    · exact hj.symm
    · exact Bool.false_ne_true (d.injective (m.injective (flip.trans hj))) |>.elim

include x in
/-- 例D.10 の幾何の標数が 2 の場合、一根の有限射は étale にならない。
幾何点は Laurent 多項式環の任意の点から取れる。 -/
theorem not_etale_radical_of_two_eq_zero (h2 : (2 : k) = 0) : ¬ Etale q₂ := by
  intro he
  letI := (radical_finite_surjective (parameter k)).1
  have h := card_fiber_radical_of_two_eq_zero (Spec.preimage x).hom h2
  rw [show Spec.map (ofHom (Spec.preimage x).hom) = x from Spec.map_preimage x] at h
  obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp h
  letI : Nonempty (Fiber x q₂) := ⟨a⟩
  letI : Subsingleton (Fiber x q₂) := ⟨fun y z => (ha y).trans (ha z).symm⟩
  haveI := isIso_of_singleton x q₂
  exact (section_test k).2.false ⟨inv q₂, IsIso.inv_hom_id _⟩

end SHIGURE.Diagnostic.Numbering
