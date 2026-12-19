import Formal.SHIGURE.Part5.Transport.MateFreeBase

/-!
# 例15.2a　結合代数の係数随伴

## Implementation notes

自由な係数拡大の Hom 対応を純テンソルの生成性で検証する。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a。係数の延長後に制限すると元の代数射に戻る。 -/
theorem specialize_prolong {A : AlgCat.{u} R} {B : AlgCat.{u} S}
    (f : A ⟶ (restrict b).obj B) : specialize b (prolong b f) = f := by
  letI := b.toAlgebra
  apply AlgCat.hom_ext R
  apply AlgHom.ext
  intro x
  exact (prolong_apply b f 1 x).trans (one_smul S (show B from f x))

/-- 例15.2a。代数射は 1 を付けた純テンソルの値で決まる。 -/
theorem prolong_specialize {A : AlgCat.{u} R} {B : AlgCat.{u} S}
    (g : base b A ⟶ B) : prolong b (specialize b g) = g := by
  letI := b.toAlgebra
  letI := Algebra.compHom B b
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply AlgCat.hom_ext S
  apply Algebra.TensorProduct.ext' (R := R) (A := S) (B := A)
  intro s x
  refine (prolong_apply b (specialize b g) s x).trans ?_
  change s • g ((1 : S) ⊗ₜ[R] x) = g (s ⊗ₜ[R] x)
  rw [← map_smul g.hom, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- 例15.2a。単位的代数の係数変更の普遍性。 -/
def baseHom (A : AlgCat.{u} R) (B : AlgCat.{u} S) : (base b A ⟶ B) ≃ (A ⟶ (restrict b).obj B) :=
  ⟨specialize b, prolong b, prolong_specialize b, specialize_prolong b⟩

/-- 例15.2a。係数 1 での評価と後合成の交換。 -/
theorem base_natural (A : AlgCat.{u} R) (B C : AlgCat.{u} S)
    (g : B ⟶ C) (f : base b A ⟶ B) :
    baseHom b A C (f ≫ g) = baseHom b A B f ≫ (restrict b).map g := rfl

/-- 例15.2a。結合代数の係数変更関手。 -/
def change : AlgCat.{u} R ⥤ AlgCat.{u} S :=
  Adjunction.leftAdjointOfEquiv (G := restrict b) (F_obj := base b) (baseHom b) (base_natural b)

/-- 例15.2a。係数 1 を付ける単位と、スカラー作用による余単位を持つ随伴。 -/
def changeAdj : change b ⊣ restrict b :=
  Adjunction.adjunctionOfEquivLeft (G := restrict b) (F_obj := base b) (baseHom b) (base_natural b)

end SHIGURE.Transport.Beck.Free
