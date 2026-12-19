import Formal.SHIGURE.Part5.Diagnostics.CopyTriangle
import Formal.SHIGURE.Part5.Diagnostics.CopyCoker
import Formal.SHIGURE.Part5.Diagnostics.CopyLow

/-!
# 例16.23　全支持三角形の面を一枚複製した後のコホモロジー

## Implementation notes

複製前の二次消滅により、面の差を読む写像の核は零になる。この写像をそのまま
線形同値にすると、抽象的に同型を選ぶ場合と違い、新面から旧面を引く向きが決まる。
面の名前には `cells` と同じ `Option` を使い、新面を `none` とする。
-/

universe r

noncomputable section
namespace SHIGURE.Diagnostic.Duplicate

/-- 例16.23 の複製後も全セルが一点上で全支持を持つ。
新面の支持は `support_eq` により複製元の支持に等しい。 -/
theorem triangle_after_full :
    let U := support triangleSupport ()
    U.FaceMono ∧ (∀ v, U.v v = Set.univ) ∧ (∀ e, U.e e = Set.univ) ∧
      (∀ f, U.f f = Set.univ) := by
  intro U
  obtain ⟨hv, he, hf⟩ := triangle_full
  obtain ⟨hn, hs, _, _⟩ := support_eq triangleSupport ()
  refine ⟨mono triangle_mono (), hv, he, ?_⟩
  rintro (_ | f)
  · exact hn.trans (hf ())
  · exact (hs f).trans (hf f)

variable (Λ : Type r) [CommRing Λ]

local notation "π" => (fun a : Option triangle.F => Option.getD a ())

/-- 例16.23 の複製後の一次消滅。旧面が残ることから低次比較の全射性を使い、
§16.8 の任意の可換係数環で `triangle_one` に帰着する。 -/
theorem triangle_after_one (x : ((cells triangle ()).cochains Λ).homology 1) : x = 0 := by
  have h : Function.Surjective π := fun f => ⟨some f, rfl⟩
  obtain ⟨y, rfl⟩ := (low_bijective triangle π h Λ 1 (Or.inr rfl)).surjective x
  rw [triangle_one Λ y, map_zero]

/-- 例16.23 の全支持三角形における差の全単射性。一般の核の計算
`range_compare` に、§16.8 の可換係数環での `triangle_two` を適用する。 -/
private theorem triangle_delta_bijective :
    Function.Bijective (delta triangle Λ π some none (fun _ => rfl)) := by
  have cover : ∀ y : Option triangle.F, y = none ∨ y ∈ Set.range some
    | none => Or.inl rfl
    | some f => Or.inr ⟨f, rfl⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, delta_surjective _ _ _ _ _ _ ?_⟩
  · intro x hx
    have hx' := LinearMap.mem_ker.mpr hx
    rw [← range_compare triangle Λ π some none (fun _ => rfl) cover] at hx'
    obtain ⟨y, rfl⟩ := hx'
    rw [triangle_two Λ y, map_zero]
  · rintro ⟨f, h⟩
    exact Option.some_ne_none f h

/-- 例16.23 の複製後の二次コホモロジーと、§16.8 の任意の可換係数環の線形同値。 -/
def triangleAfterEquiv : ((cells triangle ()).cochains Λ).homology 2 ≃ₗ[Λ] Λ :=
  LinearEquiv.ofBijective _ (triangle_delta_bijective Λ)

/-- 例16.23 の `triangleAfterEquiv` は、定義16.1 の任意の二次代表に対し
新面の値から旧面の値を引く。 -/
theorem triangle_after_equiv_top (z : Option Unit → Λ) :
    triangleAfterEquiv Λ (topClass (cells triangle ()) Λ z) = z none - z (some ()) :=
  delta_top triangle Λ π some none (fun _ => rfl) z

end SHIGURE.Diagnostic.Duplicate
