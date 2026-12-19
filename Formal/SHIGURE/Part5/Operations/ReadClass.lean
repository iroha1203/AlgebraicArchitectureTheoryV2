import Formal.SHIGURE.Part5.Operations.ReadMap

/-!
# 構成16.12　実複体の宇宙変更と一次類

## Implementation notes

実際の辺値をそのまま両方の一次類の全射的な表示に使い、微分像が一致することから同型を得る。診断側でも同じ方法を使う。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)
  (Λ : Type r) [CommRing Λ]

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module ℤ A] [Module ℤ B] [Module ℤ C]

/-- 構成16.12 の係数比較で使う商の同定。共通の代表元を持ち、零になる条件が一致する場合。 -/
def sameQuotient (p : A →ₗ[ℤ] B) (q : A →ₗ[ℤ] C) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ x, p x = 0 ↔ q x = 0) : B ≃ₗ[ℤ] C :=
  (p.quotKerEquivOfSurjective hp).symm ≪≫ₗ
    Submodule.quotEquivOfEq (LinearMap.ker p) (LinearMap.ker q) (Submodule.ext fun x => h x) ≪≫ₗ
    q.quotKerEquivOfSurjective hq

/-- 構成16.12 の商の同定は同じ代表元を保つ。 -/
theorem sameQuotient_apply (p : A →ₗ[ℤ] B) (q : A →ₗ[ℤ] C) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ x, p x = 0 ↔ q x = 0) (x : A) :
    sameQuotient p q hp hq h (p x) = q x := by
  simp only [sameQuotient, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- 構成16.12 の比較用の実複体での辺の代表。 -/
def raisedClosed (g : K.E → Moves R) :
    LinearMap.ker ((Three.complex (raised.{u,v,z} K R)).d 1 2).hom :=
  ⟨ULift.up g,by rw [LinearMap.mem_ker,raised_d_one]; rfl⟩

/-- 構成16.12 の比較用の実複体での一次類。 -/
def raisedClass (M : Cells.{z}) (B : L × S → L × S → Prop) :
    (M.E → Moves B) →ₗ[ℤ] (Three.complex (raised.{u,v,z} M B)).homology 1 :=
  (classOf (Three.complex (raised.{u,v,z} M B)) 1).comp ({
    toFun := fun g => raisedClosed (K := M) g
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : (M.E → Moves B) →ₗ[ℤ] _)

/-- 構成16.12 の比較用の実複体での代表の全射性。 -/
theorem raisedClass_surjective (M : Cells.{z}) (B : L × S → L × S → Prop) :
    Function.Surjective (raisedClass.{u,v,z} M B) := by
  intro y
  obtain ⟨x,rfl⟩ := classOf_surjective _ 1 y
  exact ⟨x.val.down,rfl⟩

/-- 構成16.12 の比較用の実複体でも元の頂点差で類の零性を判定できる。 -/
theorem raisedClass_zero (g : K.E → Moves R) :
    raisedClass.{u,v,z} K R g = 0 ↔ ∃ n, diff K R n = g := by
  change classOf _ 1 (raisedClosed.{u,v,z} (K := K) g) = 0 ↔ _
  rw [classOf_eq_zero_iff]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x.down,?_⟩
    change (Three.complex (raised.{u,v,z} K R)).d 0 1 (ULift.up x.down) = ULift.up g at hx
    rw [raised_d_zero] at hx
    exact congrArg ULift.down hx
  · rintro ⟨x,rfl⟩
    exact ⟨ULift.up x,raised_d_zero K R x⟩

end SHIGURE.Diagnostic.Operation
