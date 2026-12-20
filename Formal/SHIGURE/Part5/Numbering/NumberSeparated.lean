import Formal.SHIGURE.Part5.Numbering.NumberTwoValues
import Formal.SHIGURE.Part5.Numbering.NumberEtale
import Formal.SHIGURE.Part5.Numbering.NumberDegree
import Formal.SHIGURE.Part5.Numbering.NumberMonodromy

/-!
# 例D.10　分裂する二根の大域切断と自明なモノドロミー

## Implementation notes

命題D.9 の作用を計算するため、`separatedSections` で実際の射を構成し、
`affineSections_evaluate` でその合成の値を求める。ファイバーの点数だけでは
二つの大域切断がどの根を選ぶかを識別できない。分裂式の二根は可逆な座標の差を
持つため、この計算は体の標数によらない。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable (k : Type u) [Field k]

local notation "Pₛ" => separated (parameter k)
local notation "qₛ" => FiniteRoot.projection Pₛ

/-- 例D.10 の零の切断。体 k 上の Laurent 多項式環の整域性で根を分類する。 -/
def zeroSection : Section qₛ :=
  (separatedSections (parameter k)).symm ⟨0, Or.inl rfl⟩

/-- 例D.10 の座標 t の切断。同じ整域上で第二の根を射に移す。 -/
def parameterSection : Section qₛ :=
  (separatedSections (parameter k)).symm ⟨parameter k, Or.inr rfl⟩

/-- 例D.10 の零の切断の座標。整域上の `separatedSections` の逆写像から得る。 -/
theorem zeroSection_value : (affineSections Pₛ (zeroSection k)).val = 0 :=
  congrArg Subtype.val ((separatedSections (parameter k)).apply_symm_apply ⟨0, Or.inl rfl⟩)

/-- 例D.10 の第二の切断の座標。整域上の `separatedSections` の逆写像から得る。 -/
theorem parameterSection_value : (affineSections Pₛ (parameterSection k)).val = parameter k :=
  congrArg Subtype.val
    ((separatedSections (parameter k)).apply_symm_apply ⟨parameter k, Or.inr rfl⟩)

/-- 例D.10 の二切断は異なる。Laurent 座標の可逆性により零から区別できる。 -/
theorem zeroSection_ne_parameterSection : zeroSection k ≠ parameterSection k := by
  intro h
  apply (parameter_unit k).ne_zero
  rw [← parameterSection_value, ← h, zeroSection_value]

/-- 例D.10 の大域切断はこの二本で尽くされる。Laurent 多項式環の整域性を使う。 -/
theorem separated_section_eq (s : Section qₛ) :
    s = zeroSection k ∨ s = parameterSection k := by
  rcases (separatedSections (parameter k) s).property with h | h
  · exact Or.inl ((affineSections Pₛ).injective
      (Subtype.ext (h.trans (zeroSection_value k).symm)))
  · exact Or.inr ((affineSections Pₛ).injective
      (Subtype.ext (h.trans (parameterSection_value k).symm)))

/-- 例D.10 の大域切断の個数。整域上での分類と座標の可逆性を併せて数える。 -/
theorem card_section_separated : Nat.card (Section qₛ) = 2 :=
  Nat.card_eq_two_iff.mpr ⟨zeroSection k, parameterSection k, zeroSection_ne_parameterSection k,
    Set.eq_univ_of_forall (separated_section_eq k)⟩

variable {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ Spec (.of (LaurentPolynomial k)))

/-- 例D.10 の零の切断を任意の体値点で読む。係数写像は Spec の充満忠実性で得る。 -/
theorem evaluate_zeroSection :
    (affinePoints Pₛ (Spec.preimage x).hom x (Spec.map_preimage x)
      (evaluate x qₛ (zeroSection k))).val = 0 := by
  rw [affineSections_evaluate, zeroSection_value, map_zero]

/-- 例D.10 の第二の切断を任意の体値点で読む。係数写像で t を特殊化する。 -/
theorem evaluate_parameterSection :
    (affinePoints Pₛ (Spec.preimage x).hom x (Spec.map_preimage x)
      (evaluate x qₛ (parameterSection k))).val = (Spec.preimage x).hom (parameter k) := by
  rw [affineSections_evaluate, parameterSection_value]

/-- 例D.10 の二切断は任意の体値点で異なる根を選ぶ。係数写像は単元を保つ。 -/
theorem evaluate_zeroSection_ne_parameterSection :
    evaluate x qₛ (zeroSection k) ≠ evaluate x qₛ (parameterSection k) := by
  intro h
  apply ((parameter_unit k).map (Spec.preimage x).hom).ne_zero
  rw [← evaluate_parameterSection, ← h, evaluate_zeroSection]

/-- 例D.10 の二切断の値は任意の体値点で全根を尽くす。体上の積の消滅を使う。 -/
theorem separated_fiber_eq (y : Fiber x qₛ) :
    y = evaluate x qₛ (zeroSection k) ∨ y = evaluate x qₛ (parameterSection k) := by
  let e := affinePoints Pₛ (Spec.preimage x).hom x (Spec.map_preimage x)
  rcases (separated_eval₂ _ _ _).mp (e y).property with h | h
  · exact Or.inl (e.injective (Subtype.ext (h.trans (evaluate_zeroSection k x).symm)))
  · exact Or.inr (e.injective (Subtype.ext (h.trans (evaluate_parameterSection k x).symm)))

/-- 例D.10 の分裂式には命題D.9 で使う二根の列挙が存在する。任意の体値点を
係数写像で表し、`card_fiber_separated` の点数を使う。 -/
theorem nonempty_separated_order : Nonempty (Fin 2 ≃ Fiber x qₛ) := by
  have h : Nat.card (Fiber x qₛ) = 2 := by
    have h' := card_fiber_separated (Spec.preimage x).hom
    rwa [show Spec.map (CommRingCat.ofHom (Spec.preimage x).hom) = x from Spec.map_preimage x]
      at h'
  letI := Nat.finite_of_card_ne_zero (h ▸ two_ne_zero : Nat.card (Fiber x qₛ) ≠ 0)
  exact ⟨(Finite.equivFinOfCardEq h).symm⟩

/-- 例D.10 の分裂式のモノドロミー。命題D.9 の任意の幾何基点と列挙に対し、
有限性は `separated_finite_surjective`、étale 性は `etale_separated_parameter`、
基底の連結性は Laurent 多項式環の整域性から得る。 -/
theorem monodromy_separated [IsAlgClosed Ω] (n : ℕ) (e : Fin n ≃ Fiber x qₛ) :
    letI := (separated_finite_surjective (parameter k)).1
    letI := etale_separated_parameter k
    ∀ γ : group qₛ n x e, monodromy qₛ n x e γ = 1 := by
  letI := (separated_finite_surjective (parameter k)).1
  letI := etale_separated_parameter k
  intro γ
  apply Equiv.ext
  intro y
  apply (mem_range_evaluate qₛ n x e y).mp _ γ
  rcases separated_fiber_eq k x y with h | h
  · exact ⟨zeroSection k, h.symm⟩
  · exact ⟨parameterSection k, h.symm⟩

end SHIGURE.Diagnostic.Numbering
