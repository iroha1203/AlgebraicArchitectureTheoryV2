import Formal.SHIGURE.Part5.Geometry.RootBase
import Formal.SHIGURE.Part5.Geometry.CellDifferential

/-!
# 構成16.8・D.7　根の層の支持に関する反変性

## Implementation notes

モニック性は有限性と茎の計算で必要になる。制限の合成には整除のみを使い、
一次因子の積と特性多項式の積で同じ反変関手を用いる。
層の圏の有限直和は有限積から構成できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A : Type u} [CommRing A] {B : Scheme.{u}} (t : B ⟶ Spec (.of A))
  {S L : Type u} (P : L → Set S → A[X])
  (d : ∀ l, ∀ {V W : Set S}, V ⊆ W → P l V ∣ P l W) (Λ : Type u) [Ring Λ]

/-- 構成16.8 の支持の包含に沿う根の層の制限。 -/
def system (l : L) : (Set S)ᵒᵖ ⥤ Sheaf B.smallEtaleTopology (ModuleCat.{u+1} Λ) where
  obj V := direct (display t (P l V.unop)) Λ
  map f := restriction _ _ Λ (embed t (d l (leOfHom f.unop))) (embed_display _ _)
  map_id V := by
    simp only [embed_refl, restriction_id]
  map_comp f g := by
    simp only [restriction_comp, embed_comp]

/-- 構成16.8 の各支持で根の層を得る。 -/
theorem system_obj (l : L) (V : Set S) :
    (system t P d Λ l).obj (op V) = direct (display t (P l V)) Λ := rfl

/-- 構成16.8 の支持の包含から生じる射は根の層の実際の制限写像である。 -/
theorem system_map (l : L) {V W : Set S} (e : V ⊆ W) :
    (system t P d Λ l).map (homOfLE e).op =
      restriction _ _ Λ (embed t (d l e)) (embed_display _ _) := rfl

/-- 構成16.8 の有限直和を積から得る。小 étale site の係数層に限って使う。 -/
scoped instance finiteBiproducts (B : Scheme.{u}) (Λ : Type u) [Ring Λ] :
    HasFiniteBiproducts (Sheaf B.smallEtaleTopology (ModuleCat.{u+1} Λ)) := by
  letI : HasFiniteProducts (ModuleCat.{u+1} Λ) :=
    ⟨fun _ => ModuleCat.hasLimitsOfShape⟩
  apply HasFiniteBiproducts.of_hasFiniteProducts

variable [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 構成16.8・D.7 の小 étale site 上の診断複体。 -/
abbrev complex : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u+1} Λ)) ℤ :=
  CellSheaf.complex (C := Sheaf B.smallEtaleTopology (ModuleCat.{u+1} Λ)) (system t P d Λ) U h

end SHIGURE.Diagnostic.RootFamily
