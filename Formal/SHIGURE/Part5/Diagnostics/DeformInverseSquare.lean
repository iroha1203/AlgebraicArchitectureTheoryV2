import Formal.SHIGURE.Part5.Diagnostics.DeformPreimage
import Formal.SHIGURE.Part5.Diagnostics.DeformSquare

/-!
# 定理16.22　reading の細分と支持部分集合の包含

## Implementation notes

粗い側と細かい側で可視性の証明に使う点は異なる。両側の鎖を同じセル名の
自由加群へ埋め込むと、包含も細分の同型も係数を変えない。これにより
全射の切断を選ばずに、各次数で両方向の可換式を同じ補題から得る。
-/

open Finsupp
universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {T : Type v} {F : Type w} {X : Type u}
  {P : X → Set T} {Q : X → Set F} {A B : Set T} {C D : Set F}

/-- 定理16.22 の細分の補題。可視セルの全単射が名前を保つとき、基底公式から
全体への埋め込みは全単射に沿う線形同型と可換になる。 -/
private theorem embed_names (Λ : Type r) [CommRing Λ] (a : Seen P A ≃ Seen Q C)
    (ha : ∀ x, (a x).val = x.val) (z : Seen P A →₀ Λ) :
    embed Λ Q C (Finsupp.domLCongr (R := Λ) a z) = embed Λ P A z := by
  refine on_basis ((embed Λ Q C).comp (Finsupp.domLCongr a).toLinearMap)
    (embed Λ P A) ?_ z
  intro x
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, domLCongr_single, embed_single,
    embed_single, ha]

/-- 定理16.22 の細分の補題。二つの支持の包含と名前を保つ全単射を各次数で比較する。
細分では細かい側の包含は逆像の単調性から従う。 -/
private theorem inclusion_names (Λ : Type r) [CommRing Λ] (i : A ⊆ B) (j : C ⊆ D)
    (a : Seen P A ≃ Seen Q C) (b : Seen P B ≃ Seen Q D)
    (ha : ∀ x, (a x).val = x.val) (hb : ∀ x, (b x).val = x.val) (z : Seen P A →₀ Λ) :
    inclusion Λ Q j (Finsupp.domLCongr (R := Λ) a z) =
      Finsupp.domLCongr (R := Λ) b (inclusion Λ P i z) := by
  apply embed_injective D Λ Q
  rw [embed_inclusion, embed_names Λ a ha, embed_names Λ b hb, embed_inclusion]

/-- 定理16.22 の細分による鎖同型の両方向の自然性。定義16.1 の face 単調性を
細分へ移すのは `inverse_mono`。可換係数環、reading の全射と任意の支持部分集合の
包含は定理16.22 に由来し、可視セルの対応は `inverseNames` で構成する。 -/
theorem inverse_square {K : Cells.{u}} {U : Support K T} (Λ : Type r) [CommRing Λ]
    (hu : U.FaceMono) {ρ : F → T} (h : Function.Surjective ρ) {A B : Set T} (inc : A ⊆ B) :
    (Chain.inclusion Λ (inverse_mono hu ρ) (Set.preimage_mono inc)).comp
        ((inverseNames hu h A).strong Λ).both.hom =
      ((inverseNames hu h B).strong Λ).both.hom.comp (Chain.inclusion Λ hu inc) ∧
    (Chain.inclusion Λ hu inc).comp ((inverseNames hu h A).strong Λ).both.inv =
      ((inverseNames hu h B).strong Λ).both.inv.comp
        (Chain.inclusion Λ (inverse_mono hu ρ) (Set.preimage_mono inc)) := by
  let a := inverseNames hu h A
  let b := inverseNames hu h B
  have j : ρ ⁻¹' A ⊆ ρ ⁻¹' B := Set.preimage_mono inc
  constructor
  · exact Chain.ext_maps
      (inclusion_names Λ inc j a.v b.v (fun _ => rfl) (fun _ => rfl))
      (inclusion_names Λ inc j a.e b.e (fun _ => rfl) (fun _ => rfl))
      (inclusion_names Λ inc j a.f b.f (fun _ => rfl) (fun _ => rfl))
  · exact Chain.ext_maps
      (inclusion_names Λ j inc a.v.symm b.v.symm (fun _ => rfl) (fun _ => rfl))
      (inclusion_names Λ j inc a.e.symm b.e.symm (fun _ => rfl) (fun _ => rfl))
      (inclusion_names Λ j inc a.f.symm b.f.symm (fun _ => rfl) (fun _ => rfl))

end SHIGURE.Diagnostic.Deformation
