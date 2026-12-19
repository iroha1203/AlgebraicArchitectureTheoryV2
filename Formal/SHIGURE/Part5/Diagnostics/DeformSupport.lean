import Formal.SHIGURE.Part5.Diagnostics.DeformChain
import Formal.SHIGURE.Part5.Diagnostics.Visible

/-!
# 定理16.22　基底像の支持と部分集合への制限

## Implementation notes

可視性の証明を選び直して写像を定義すると、自然性の比較で余分な選択が生じる。可視セルの自由加群を全体の鎖に単射で入れてから出力を制限する。係数ごとの支持包含があれば、この操作で情報は失われない。
-/

open Finsupp
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type w} [CommRing Λ]
variable {T : Type v} {X Y : Type*} {U : Support K T} {W : Support L T}
  {B : X → Set T} {C : Y → Set T}

/-- 定理16.22 で一つの次数の基底像に課す支持包含。 -/
def Keeps (B : X → Set T) (C : Y → Set T) (a : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) : Prop :=
  ∀ x y, a (single x 1) y ≠ 0 → B x ⊆ C y

/-- 定理16.22 の鎖写像の各基底像における支持条件。 -/
structure Chain.Supported (a : Chain K L Λ) (U : Support K T) (W : Support L T) : Prop where
  /-- 頂点の支持包含。 -/
  v : Keeps U.v W.v a.v
  /-- 辺の支持包含。 -/
  e : Keeps U.e W.e a.e
  /-- 面の支持包含。 -/
  f : Keeps U.f W.f a.f

/-- 定理16.22 の収縮の両写像とホモトピーが支持を保つ条件。 -/
structure Strong.Supported (d : Strong K L Λ) (U : Support K T) (W : Support L T) : Prop where
  /-- 戻す写像の支持条件。 -/
  r : d.r.Supported W U
  /-- 送る写像の支持条件。 -/
  s : d.s.Supported U W
  /-- 頂点から辺への支持条件。 -/
  h₀ : Keeps W.v W.e d.h₀
  /-- 辺から面への支持条件。 -/
  h₁ : Keeps W.e W.f d.h₁

/-- 定理16.22 の支持部分集合に出会うセル。定義16.1 と同じ部分型で表す。 -/
abbrev Seen (B : X → Set T) (A : Set T) := {x // ∃ t, t ∈ B x ∧ t ∈ A}

/-- 定理16.22 の可視セルの鎖を全体へ入れる。 -/
def embed (Λ : Type w) [CommRing Λ] (B : X → Set T) (A : Set T) :
    (Seen B A →₀ Λ) →ₗ[Λ] (X →₀ Λ) :=
  lmapDomain Λ Λ Subtype.val

variable (A : Set T)

/-- 定理16.22 の包含は可視基底の名前を保つ。 -/
theorem embed_single (x : Seen B A) (b : Λ) :
    embed Λ B A (single x b) = single x.val b :=
  mapDomain_single

/-- 定理16.22 の包含は単射。 -/
theorem embed_injective (Λ : Type w) [CommRing Λ] (B : X → Set T) :
    Function.Injective (embed Λ B A) :=
  mapDomain_injective Subtype.val_injective

/-- 定理16.22 の基底像を可視部分系で読む線形写像。 -/
def cut (B : X → Set T) (C : Y → Set T) (a : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) :
    (Seen B A →₀ Λ) →ₗ[Λ] (Seen C A →₀ Λ) :=
  (lsubtypeDomain {y | ∃ t, t ∈ C y ∧ t ∈ A}).comp (a.comp (embed Λ B A))

/-- 定理16.22 の支持条件により可視部分への制限は全体への包含と可換。 -/
theorem Keeps.embed_cut {a : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)} (h : Keeps B C a)
    (z : Seen B A →₀ Λ) : embed Λ C A (cut A B C a z) = a (embed Λ B A z) := by
  refine on_basis ((embed Λ C A).comp (cut A B C a)) (a.comp (embed Λ B A)) ?_ z
  intro x
  change embed Λ C A (lsubtypeDomain (R := Λ) {y | ∃ t, t ∈ C y ∧ t ∈ A}
    (a (embed Λ B A (single x 1)))) = a (embed Λ B A (single x 1))
  rw [embed_single]
  ext y
  by_cases hy : ∃ t, t ∈ C y ∧ t ∈ A
  · exact mapDomain_apply Subtype.val_injective
      (lsubtypeDomain (R := Λ) {y | ∃ t, t ∈ C y ∧ t ∈ A} (a (single x.val 1)))
      (⟨y,hy⟩ : Seen C A)
  · rw [embed,lmapDomain_apply,mapDomain_notin_range]
    · symm
      by_contra he
      obtain ⟨t,ht,ha⟩ := x.property
      exact hy ⟨t,h x.val y he ht,ha⟩
    · rintro ⟨i,rfl⟩
      exact hy i.property

/-- 定理16.22 の係数が一つのときの支持条件。零環にも十分条件を与える。 -/
theorem keeps_of_single {X Y : Type*} {T : Type v}
    (B : X → Set T) (C : Y → Set T) (a : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ))
    (g : X → Y) (h : ∀ x, a (single x 1) = single (g x) 1)
    (hs : ∀ x, B x ⊆ C (g x)) : Keeps B C a := by
  intro x y hy
  rw [h] at hy
  have e : g x = y := by
    by_contra e
    exact hy (Finsupp.single_eq_of_ne (Ne.symm e))
  exact e ▸ hs x

end SHIGURE.Diagnostic.Deformation
