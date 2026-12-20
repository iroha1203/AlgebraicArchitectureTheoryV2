import Formal.SHIGURE.Part5.Geometry.RootProduct

/-!
# 構成16.8・D.7　空支持と一点の読み出し

## Implementation notes

基底への射の任意の点について空支持の根が存在しないことを、スキームの点で調べる。
一点の正例は評価値から有限根代数の点を作る。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A : Type u} [CommRing A] {B : Scheme.{u}} (t : B ⟶ Spec (.of A)) {S L : Type u} [Finite S]

/-- 構成16.8 の空支持では根スキームは空になる。基底を変えても同じである。 -/
theorem empty_scalar (a : L → S → A) (l : L) :
    IsEmpty (scheme t (product (linear a) l ∅)) := by
  rw [product_linear]
  have hz : ∀ [F : Fintype (∅ : Set S)], split (fun s : (∅ : Set S) => a l s) = 1 :=
    by intro F; exact split_empty _
  simp only [hz]
  exact ⟨fun z => (isEmpty_spec_one A).false (toModel t _ z)⟩

/-- 構成16.8 の一点の読み出しは、係数環の幾何点ごとに根を与える。 -/
theorem has_scalar (a : L → S → A) (l : L) (V : Set S) (s : S) (hs : s ∈ V)
    {Ω : Type u} [Field Ω] (b : A →+* Ω) :
    b (a l s) ∈ values (product (linear a) l V) b := by
  classical
  letI := Fintype.ofFinite S
  rw [product_linear, values_split]
  exact ⟨⟨s,hs⟩, rfl⟩

/-- 構成16.8 のスキーム上の一次因子による複体の微分の二乗は零。 -/
theorem scalar_d_squared (a : L → S → A) (Λ : Type u) [Ring Λ]
    [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    (scalarComplex t a Λ U h).d 0 1 ≫ (scalarComplex t a Λ U h).d 1 2 = 0 :=
  HomologicalComplex.d_comp_d _ _ _ _

end SHIGURE.Diagnostic.RootFamily
