import Formal.SHIGURE.Part5.Transport.CompatibilityRow

/-!
# 構成14.10c　点の作用で図式の法則を検査する

## Implementation notes

具体例では恒等と合成をラベルとベクトルの計算に還元する。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
variable {B : J ⥤ PolynomialTheory.{u}}

/-- ラベル付き点での恒等と合成から全圏の図式を得る。 -/
def ofActions (M : ∀ j, NaturalModels R (B.obj j).obj)
    (a : ∀ {i j : J}, (i ⟶ j) →
      ((⟨B.obj i, M i⟩ : TotalCategory (polynomialTotalSemantics R)) ⟶ ⟨B.obj j, M j⟩))
    (base : ∀ {i j : J} (f : i ⟶ j), (a f).base = B.map f)
    (unit : ∀ j (L : Type u) [CommRing L] [Algebra R L] x,
      PolynomialIndexedPoints.map L (a (𝟙 j)) x = x)
    (comp : ∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l)
      (L : Type u) [CommRing L] [Algebra R L] x,
      PolynomialIndexedPoints.map L (a (f ≫ g)) x =
        PolynomialIndexedPoints.map L (a g) (PolynomialIndexedPoints.map L (a f) x)) :
    Row R B where
  model := M
  act := a
  over := base
  unit j := by
    apply total_hom_ext ((base _).trans (B.map_id j))
    intro L _ _
    rw [PolynomialIndexedPoints.map_id]
    exact funext (unit j L)
  comp f g := by
    apply total_hom_ext
    · change _ = (a f).base ≫ (a g).base
      rw [base, B.map_comp, base, base]
    intro L _ _
    rw [PolynomialIndexedPoints.map_comp]
    exact funext (comp f g L)

end SHIGURE.Transport.Constraint.Compatibility.Supported
