import Formal.SHIGURE.Part5.Operations.ReadComplex

/-!
# 構成16.12　実際の複体から診断複体への射

## Implementation notes

次数二は面がないので零写像を使う。整数スカラーで揃えた短複体の射を整数次数全体に延長する。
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

/-- 構成16.12 の実際の微分と可視セルの微分を結ぶ短複体の射。 -/
def readShort (hk : Simple K) : raised.{u,max v r,z} K R ⟶ integralView P Λ where
  τ₁ := ModuleCat.ofHom ((readVertex P h Λ).comp ULift.moduleEquiv.toLinearMap)
  τ₂ := ModuleCat.ofHom ((readEdge P h Λ).comp ULift.moduleEquiv.toLinearMap)
  τ₃ := 0
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (read_diff P h Λ x.down).symm
  comm₂₃ := by
    rw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact diagnostic_closed P Λ hk (readEdge P h Λ y.down)

/-- 構成16.12 のコチェイン写像 F。診断複体は定義16.1 の支持から独立に生成する。 -/
def F : Three.complex (raised.{u,max v r,z} K R) ⟶ Three.complex (integralView P Λ) :=
  Three.map (readShort P h Λ hk)

/-- 構成16.12 の F の頂点での作用は可視頂点の読み取り。 -/
theorem F_zero (n : K.V → Moves R) :
    (F P h Λ hk).f 0 (ULift.up n) = readVertex P h Λ n := rfl

/-- 構成16.12 の F の辺での作用は可視辺の読み取り。 -/
theorem F_one (g : K.E → Moves R) :
    (F P h Λ hk).f 1 (ULift.up g) = readEdge P h Λ g := rfl

/-- 構成16.12 の F の面での作用は零。 -/
theorem F_two : (F P h Λ hk).f 2 = 0 := rfl

end SHIGURE.Diagnostic.Operation
