import Formal.SHIGURE.Part5.Diagnostics.DeformRestrict

/-!
# 定理16.22　支持部分集合の包含と収縮の自然性

## Implementation notes

§16.8 の包含 `K[A] ⟶ K[B]` は可視性に使う点をそのまま保ち、セル名も変えない。
各次数でこの写像を `Finsupp.lmapDomain` により線形に延長する。個々の変形の
基底像を再計算すると合成のたびに同じ検査が必要になるため、全体の鎖への単射と
`Keeps.embed_cut` から鎖写像とホモトピーに共通の可換式を導く。
`simps` の生成補題は包含の三成分を各次数の基底の包含に戻す向きにだけ簡約し、定義全体の展開を避ける。
-/

open Finsupp
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {Λ : Type w} [CommRing Λ] {T : Type v} {X Y : Type*}
  {U : Support K T} {W : Support L T} {P : X → Set T} {Q : Y → Set T} {A B C : Set T}

/-- 定理16.22 の各次数での包含。§16.8 の任意の支持集合の包含を可視性の点に用いる。 -/
def inclusion (Λ : Type w) [CommRing Λ] (P : X → Set T) (h : A ⊆ B) :
    (Seen P A →₀ Λ) →ₗ[Λ] (Seen P B →₀ Λ) :=
  lmapDomain Λ Λ fun x => ⟨x.val, by
    obtain ⟨t, ht, ha⟩ := x.property
    exact ⟨t, ht, h ha⟩⟩

/-- 定理16.22 の包含の API。§16.8 の可視セルの名前は全体へ入れても同じである。 -/
theorem embed_inclusion (h : A ⊆ B) (x : Seen P A →₀ Λ) :
    embed Λ P B (inclusion Λ P h x) = embed Λ P A x :=
  mapDomain_comp.symm

/-- 定理16.22 の包含の API。§16.8 の全体への単射から各次数の単射性が従う。 -/
theorem inclusion_injective (Λ : Type w) [CommRing Λ] (P : X → Set T) (h : A ⊆ B) :
    Function.Injective (inclusion Λ P h) := by
  intro x y e
  apply embed_injective A Λ P
  rw [← embed_inclusion h, ← embed_inclusion h y, e]

/-- 定理16.22 の包含の API。§16.8 の同じ集合への包含は恒等写像になる。 -/
theorem inclusion_refl (x : Seen P A →₀ Λ) : inclusion Λ P (Set.Subset.refl A) x = x :=
  mapDomain_id

/-- 定理16.22 の包含の API。§16.8 の二つの包含を続けると合成の包含になる。 -/
theorem inclusion_trans (h : A ⊆ B) (k : B ⊆ C) (x : Seen P A →₀ Λ) :
    inclusion Λ P k (inclusion Λ P h x) = inclusion Λ P (h.trans k) x :=
  mapDomain_comp.symm

/-- 定理16.22 の制限の API。非零係数の像セルに対する本文の支持包含から、
異なる次数間の写像も含めて任意の支持部分集合の包含と可換になる。 -/
theorem Keeps.inclusion_cut {a : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)} (ha : Keeps P Q a)
    (h : A ⊆ B) (x : Seen P A →₀ Λ) :
    inclusion Λ Q h (cut A P Q a x) = cut B P Q a (inclusion Λ P h x) := by
  apply embed_injective B Λ Q
  rw [embed_inclusion, ha.embed_cut, ha.embed_cut, embed_inclusion]

namespace Chain

/-- 定理16.22 の包含鎖写像。定義16.1 の face 単調性により二つの微分が
§16.8 の両部分系で定まる。各射影を対応する次数の包含に簡約する。 -/
@[simps v e f]
def inclusion (Λ : Type w) [CommRing Λ] (hu : U.FaceMono) (h : A ⊆ B) :
    Chain (U.visible hu A) (U.visible hu B) Λ where
  v := Deformation.inclusion Λ U.v h
  e := Deformation.inclusion Λ U.e h
  f := Deformation.inclusion Λ U.f h
  comm₁ x := by
    apply embed_injective B Λ U.v
    erw [embed_boundary1, embed_inclusion, embed_inclusion, embed_boundary1]
  comm₂ x := by
    apply embed_injective B Λ U.e
    erw [embed_boundary2, embed_inclusion, embed_inclusion, embed_boundary2]

variable (a : Chain K L Λ) (ha : a.Supported U W) (hu : U.FaceMono) (hw : W.FaceMono)
  (h : A ⊆ B)

/-- 定理16.22 の鎖写像の自然性。定義16.1 の両支持で、頂点の基底像に本文の支持条件を使う。 -/
theorem inclusion_restrict_v (x : (U.visible hu A).V →₀ Λ) :
    (inclusion Λ hw h).v ((a.restrict ha hu hw A).v x) =
      (a.restrict ha hu hw B).v ((inclusion Λ hu h).v x) :=
  ha.v.inclusion_cut h x

/-- 定理16.22 の鎖写像の自然性。定義16.1 の両支持で、辺の基底像に本文の支持条件を使う。 -/
theorem inclusion_restrict_e (x : (U.visible hu A).E →₀ Λ) :
    (inclusion Λ hw h).e ((a.restrict ha hu hw A).e x) =
      (a.restrict ha hu hw B).e ((inclusion Λ hu h).e x) :=
  ha.e.inclusion_cut h x

/-- 定理16.22 の鎖写像の自然性。定義16.1 の両支持で、面の基底像に本文の支持条件を使う。 -/
theorem inclusion_restrict_f (x : (U.visible hu A).F →₀ Λ) :
    (inclusion Λ hw h).f ((a.restrict ha hu hw A).f x) =
      (a.restrict ha hu hw B).f ((inclusion Λ hu h).f x) :=
  ha.f.inclusion_cut h x

end Chain

variable (d : Strong K L Λ) (hd : d.Supported U W) (hu : U.FaceMono) (hw : W.FaceMono)
  (h : A ⊆ B)

/-- 定理16.22 の式(16.22a)の自然性。定義16.1 の可視部分系で、頂点から辺への
ホモトピーに本文の支持条件を使う。 -/
theorem Strong.inclusion_restrict_h₀ (x : (W.visible hw A).V →₀ Λ) :
    (Chain.inclusion Λ hw h).e ((d.restrict hd hu hw A).h₀ x) =
      (d.restrict hd hu hw B).h₀ ((Chain.inclusion Λ hw h).v x) :=
  hd.h₀.inclusion_cut h x

/-- 定理16.22 の式(16.22a)の自然性。定義16.1 の可視部分系で、辺から面への
ホモトピーに本文の支持条件を使う。 -/
theorem Strong.inclusion_restrict_h₁ (x : (W.visible hw A).E →₀ Λ) :
    (Chain.inclusion Λ hw h).f ((d.restrict hd hu hw A).h₁ x) =
      (d.restrict hd hu hw B).h₁ ((Chain.inclusion Λ hw h).e x) :=
  hd.h₁.inclusion_cut h x

end SHIGURE.Diagnostic.Deformation
