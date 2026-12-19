import Formal.SHIGURE.Part5.Operations.ReadClass

/-!
# 構成16.12　診断の整数表示と元の一次類

## Implementation notes

診断の可視辺関数を整数加群としても同じ代表に使う。面が空であることを両表示の閉性に使う。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)
  (Λ : Type r) [CommRing Λ]

variable (hk : Simple K)

/-- 構成16.12 の可視辺関数の診断類。定義16.1 の係数を保ち、整数線形写像として読む。 -/
def visibleClass : Family.C1 P.visible Λ →ₗ[ℤ] P.H Λ 1 :=
  ((classOf (P.complex Λ) 1).restrictScalars ℤ).comp ({
    toFun := fun y => ⟨y,diagnostic_closed P Λ hk y⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : Family.C1 P.visible Λ →ₗ[ℤ] _)

/-- 構成16.12 の診断で全ての一次類は可視辺関数から得られる。 -/
theorem visibleClass_surjective : Function.Surjective (visibleClass P Λ hk) := by
  intro y
  obtain ⟨x,rfl⟩ := classOf_surjective (P.complex Λ) 1 y
  exact ⟨x.val,rfl⟩

/-- 構成16.12 の診断類の消滅を可視頂点のポテンシャルで記述する。 -/
theorem visibleClass_zero (g : Family.C1 P.visible Λ) :
    visibleClass P Λ hk g = 0 ↔ ∃ b : Family.C0 P.visible Λ, (P.complex Λ).d 0 1 b = g :=
  classOf_eq_zero_iff (P.complex Λ) 1 ⟨g,diagnostic_closed P Λ hk g⟩

/-- 構成16.12 の整数表示でも可視辺関数は閉じている。 -/
def integralClosed (y : Family.C1 P.visible Λ) :
    LinearMap.ker ((Three.complex (integralView P Λ)).d 1 2).hom :=
  ⟨y,(integralView_d_one P Λ y).trans (diagnostic_closed P Λ hk y)⟩

/-- 構成16.12 の整数表示の診断類。 -/
def integralClass : Family.C1 P.visible Λ →ₗ[ℤ] (Three.complex (integralView P Λ)).homology 1 :=
  (classOf _ 1).comp ({
    toFun := integralClosed P Λ hk
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : Family.C1 P.visible Λ →ₗ[ℤ] _)

/-- 構成16.12 の整数表示の全ての一次類に可視辺の代表がある。 -/
theorem integralClass_surjective : Function.Surjective (integralClass P Λ hk) := by
  intro y
  obtain ⟨x,rfl⟩ := classOf_surjective _ 1 y
  exact ⟨x.val,rfl⟩

/-- 構成16.12 の整数表示と定義16.1 の診断の零性は一致する。 -/
theorem integralClass_zero (y : Family.C1 P.visible Λ) :
    integralClass P Λ hk y = 0 ↔ visibleClass P Λ hk y = 0 := by
  change classOf _ 1 (integralClosed P Λ hk y) = 0 ↔ _
  rw [classOf_eq_zero_iff,visibleClass_zero]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,(integralView_d_zero P Λ b).symm.trans hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(integralView_d_zero P Λ b).trans hb⟩

/-- 構成16.12 の整数表示から定義16.1 の診断の一次への同型。 -/
def diagnosticEquiv := sameQuotient (integralClass P Λ hk)
  (visibleClass P Λ hk) (integralClass_surjective P Λ hk)
  (visibleClass_surjective P Λ hk) (integralClass_zero P Λ hk)

/-- 構成16.12 の診断の同型は可視辺の値を変えない。 -/
theorem diagnosticEquiv_apply (y : Family.C1 P.visible Λ) :
    diagnosticEquiv P Λ hk (integralClass P Λ hk y) = visibleClass P Λ hk y :=
  sameQuotient_apply (integralClass P Λ hk) (visibleClass P Λ hk)
    (integralClass_surjective P Λ hk) (visibleClass_surjective P Λ hk) (integralClass_zero P Λ hk) y

end SHIGURE.Diagnostic.Operation
