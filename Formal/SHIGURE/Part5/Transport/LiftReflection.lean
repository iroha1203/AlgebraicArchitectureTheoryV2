import Formal.SHIGURE.Part5.Transport.Lift

/-!
# 定理15.8　適合性の反映と持ち上げの存在

## Implementation notes

反映の同値の両辺はそれぞれ保存条件を含意するため、保存を独立の仮定に置かず、
核を含む部分群が像から復元できることを用いる。持ち上げの存在も任意の δ : Q で扱い、
§15.5 の制限準同型へ移るときに保存条件を使って値域を Δ に絞る。
-/

namespace SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q] (r : G →* Q)
  (Γ : Subgroup G) (Δ : Subgroup Q)

/-- 定理15.8 前半の主定理。本文の任意の群準同型と二つの部分群について、
反映を核の包含と像の等号で特徴づける。 -/
theorem comap_eq_iff :
    Δ.comap r = Γ ↔ r.ker ≤ Γ ∧ Γ.map r = Δ ⊓ r.range := by
  have himage : (Δ.comap r).map r = Δ ⊓ r.range :=
    (Subgroup.map_comap_eq r Δ).trans (inf_comm _ _)
  have hker := Subgroup.ker_le_comap r Δ
  constructor
  · rintro rfl
    exact ⟨hker, himage⟩
  · rintro ⟨hk, hm⟩
    exact Subgroup.map_injective_of_ker_le r hker hk (himage.trans hm.symm)

/-- 定理15.8 の持ち上げ存在の主定理。本文で指定する Δ の元を含め、
任意の δ について Γ 内の持ち上げの存在を像への所属で判定する。 -/
theorem nonempty_fiber_iff_mem_map (δ : Q) :
    Nonempty (Fiber r Γ δ) ↔ δ ∈ Γ.map r := by
  constructor
  · rintro ⟨⟨g, hg⟩⟩
    exact ⟨g, g.property, hg⟩
  · rintro ⟨g, hg, hr⟩
    exact ⟨⟨⟨g, hg⟩, hr⟩⟩

/-- 定理15.8 の保存条件 h のもとで、§15.5 の制限準同型による δ の原像の存在を
適合持ち上げの存在に移す `restricted` の API 補題。 -/
theorem exists_restricted_eq_iff_nonempty_fiber (h : Γ.map r ≤ Δ) (δ : Δ) :
    (∃ g, restricted r Γ Δ h g = δ) ↔ Nonempty (Fiber r Γ δ) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, (restricted_apply r Γ Δ h g).symm⟩⟩
  · rintro ⟨⟨g, hg⟩⟩
    exact ⟨g, Subtype.ext ((restricted_apply r Γ Δ h g).trans hg)⟩

/-- §15.5 の全射仮定を定理15.8 の像で判定する `restricted` の API 補題。
h は定理15.8 の保存条件であり、Δ のすべての元の持ち上げを一括して扱う。 -/
theorem restricted_surjective_iff_map_eq (h : Γ.map r ≤ Δ) :
    Function.Surjective (restricted r Γ Δ h) ↔ Γ.map r = Δ := by
  have lift (δ : Δ) : (∃ g, restricted r Γ Δ h g = δ) ↔ (δ : Q) ∈ Γ.map r :=
    (exists_restricted_eq_iff_nonempty_fiber r Γ Δ h δ).trans
      (nonempty_fiber_iff_mem_map r Γ δ)
  constructor
  · intro hs
    exact le_antisymm h fun δ hδ => (lift ⟨δ, hδ⟩).mp (hs ⟨δ, hδ⟩)
  · intro hm δ
    apply (lift δ).mpr
    rw [hm]
    exact δ.property

end SHIGURE.Transport.Lifting
