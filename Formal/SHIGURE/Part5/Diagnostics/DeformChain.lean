import Formal.SHIGURE.Part5.Diagnostics.CellDual

/-!
# 定理16.22　セル系の鎖写像と強変形収縮

## Implementation notes

基底の像は一般に複数のセルの線形結合になる。退化だけを許す命題16.2 の対応の代わりに、定義16.1 の自由加群で各次数の線形写像を取り、二つの微分との可換式を課す。式(16.22a)は各次数の任意の鎖で述べ、支持を制限した後にも同じ型を用いる。
-/

open Finsupp
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type w} [CommRing Λ]

/-- 定理16.22 の三項の鎖写像。セル系以外の次数は全て零。 -/
structure Chain (K L : Cells.{u}) (Λ : Type w) [CommRing Λ] where
  /-- 頂点の鎖写像。 -/
  v : (K.V →₀ Λ) →ₗ[Λ] (L.V →₀ Λ)
  /-- 辺の鎖写像。 -/
  e : (K.E →₀ Λ) →ₗ[Λ] (L.E →₀ Λ)
  /-- 面の鎖写像。 -/
  f : (K.F →₀ Λ) →ₗ[Λ] (L.F →₀ Λ)
  /-- 端点との可換式。 -/
  comm₁ : ∀ x, L.boundary1 Λ (e x) = v (K.boundary1 Λ x)
  /-- 三辺との可換式。 -/
  comm₂ : ∀ x, L.boundary2 Λ (f x) = e (K.boundary2 Λ x)

/-- 定理16.22 の式(16.22a)を満たす明示的な強変形収縮。K を小さい側とする。 -/
structure Strong (K L : Cells.{u}) (Λ : Type w) [CommRing Λ] where
  /-- 元の系に戻す鎖写像。 -/
  r : Chain L K Λ
  /-- 新しい系に送る鎖写像。 -/
  s : Chain K L Λ
  /-- 新しい系の頂点から辺への写像。 -/
  h₀ : (L.V →₀ Λ) →ₗ[Λ] (L.E →₀ Λ)
  /-- 新しい系の辺から面への写像。 -/
  h₁ : (L.E →₀ Λ) →ₗ[Λ] (L.F →₀ Λ)
  /-- 頂点での左逆。 -/
  rs₀ : ∀ x, r.v (s.v x) = x
  /-- 辺での左逆。 -/
  rs₁ : ∀ x, r.e (s.e x) = x
  /-- 面での左逆。 -/
  rs₂ : ∀ x, r.f (s.f x) = x
  /-- 頂点でのホモトピー式。 -/
  hom₀ : ∀ x, x - s.v (r.v x) = L.boundary1 Λ (h₀ x)
  /-- 辺でのホモトピー式。 -/
  hom₁ : ∀ x, x - s.e (r.e x) = L.boundary2 Λ (h₁ x) + h₀ (L.boundary1 Λ x)
  /-- 面でのホモトピー式。 -/
  hom₂ : ∀ x, x - s.f (r.f x) = h₁ (L.boundary2 Λ x)

/-- 定理16.22 の鎖写像の恒等射。 -/
def Chain.ident (K : Cells.{u}) (Λ : Type w) [CommRing Λ] : Chain K K Λ where
  v := LinearMap.id
  e := LinearMap.id
  f := LinearMap.id
  comm₁ _ := rfl
  comm₂ _ := rfl

/-- 定理16.22 の長さ零の列の収縮。 -/
def Strong.ident (K : Cells.{u}) (Λ : Type w) [CommRing Λ] : Strong K K Λ where
  r := Chain.ident K Λ
  s := Chain.ident K Λ
  h₀ := 0
  h₁ := 0
  rs₀ _ := rfl
  rs₁ _ := rfl
  rs₂ _ := rfl
  hom₀ x := by change x - x = _; rw [sub_self,LinearMap.zero_apply,map_zero]
  hom₁ x := by change x - x = _; rw [sub_self,LinearMap.zero_apply,map_zero,
    LinearMap.zero_apply,add_zero]
  hom₂ x := (sub_self x)

/-- 定理16.22 の基底による線形写像の比較。空の添字でも使える。 -/
theorem on_basis {X Y : Type*} [AddCommGroup Y] [Module Λ Y]
    (a b : (X →₀ Λ) →ₗ[Λ] Y) (h : ∀ x, a (single x 1) = b (single x 1)) :
    ∀ z, a z = b z := by
  have e : a = b := (llift Y Λ Λ X).symm.injective (funext h)
  exact LinearMap.congr_fun e

/-- 定理16.22 の鎖写像の構成補助。基底上の可換式は `r` と `s` の各表から証明する。 -/
def liftChain {K L : Cells.{u}} {Λ : Type w} [CommRing Λ]
    (v : K.V → (L.V →₀ Λ)) (e : K.E → (L.E →₀ Λ)) (f : K.F → (L.F →₀ Λ))
    (he : ∀ a, L.boundary1 Λ (e a) = v (K.t a) - v (K.s a))
    (hf : ∀ g, L.boundary2 Λ (f g) = e (K.e01 g) - e (K.e02 g) + e (K.e12 g)) :
    Chain K L Λ where
  v := linearCombination Λ v
  e := linearCombination Λ e
  f := linearCombination Λ f
  comm₁ := on_basis ((L.boundary1 Λ).comp (linearCombination Λ e))
    ((linearCombination Λ v).comp (K.boundary1 Λ)) fun a => by
      simp only [LinearMap.comp_apply, Cells.boundary1_single, map_sub,
        linearCombination_single, one_smul, he]
  comm₂ := on_basis ((L.boundary2 Λ).comp (linearCombination Λ f))
    ((linearCombination Λ e).comp (K.boundary2 Λ)) fun g => by
      simp only [LinearMap.comp_apply, Cells.boundary2_single, map_add, map_sub,
        linearCombination_single, one_smul, hf]

/-- 定理16.22 の基底表からの延長は各次数の指定された像を持つ。 -/
theorem liftChain_apply
    (v : K.V → (L.V →₀ Λ)) (e : K.E → (L.E →₀ Λ)) (f : K.F → (L.F →₀ Λ))
    (he : ∀ a, L.boundary1 Λ (e a) = v (K.t a) - v (K.s a))
    (hf : ∀ g, L.boundary2 Λ (f g) = e (K.e01 g) - e (K.e02 g) + e (K.e12 g)) :
    let c := liftChain v e f he hf
    (∀ x, c.v (single x 1) = v x) ∧ (∀ a, c.e (single a 1) = e a) ∧
      (∀ g, c.f (single g 1) = f g) := by
  simp only [liftChain,linearCombination_single,one_smul,and_self,implies_true]

end SHIGURE.Diagnostic.Deformation
