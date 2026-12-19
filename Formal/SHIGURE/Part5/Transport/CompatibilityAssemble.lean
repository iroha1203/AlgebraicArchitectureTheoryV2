import Formal.SHIGURE.Part5.Transport.CompatibilityRow

/-!
# 構成14.10c　保持点の作用から図式を構成

## Implementation notes

支持から個々の射を得れば、恒等と合成は理論図式の法則と保持点の包含の単射性から従う。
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
variable {B C : J ⥤ PolynomialTheory.{u}}

/-- 頂点の指定と包含、各射上の制限を与えて意味図式を作る。 -/
def assemble (X : Row R B)
    (M : ∀ j, NaturalModels R (C.obj j).obj)
    (p : ∀ j (L : Type u), Points L (R := R) ⟨C.obj j, M j⟩ →
      Points L ((diagram X).obj j))
    (inj : ∀ j L, Function.Injective (p j L))
    (a : ∀ {i j : J}, (i ⟶ j) →
      ((⟨C.obj i, M i⟩ : TotalCategory (polynomialTotalSemantics R)) ⟶ ⟨C.obj j, M j⟩))
    (base : ∀ {i j : J} (f : i ⟶ j), (a f).base = C.map f)
    (keep : ∀ {i j : J} (f : i ⟶ j) (L : Type u) [CommRing L] [Algebra R L] x,
      p j L (PolynomialIndexedPoints.map L (a f) x) =
      PolynomialIndexedPoints.map L (X.act f) (p i L x)) : Row R C where
  model := M
  act := a
  over := base
  unit j := by
    apply total_hom_ext ((base _).trans (C.map_id j))
    intro L _ _
    funext x
    apply inj j L
    rw [keep, X.unit, PolynomialIndexedPoints.map_id, PolynomialIndexedPoints.map_id]
    rfl
  comp {i j l} f g := by
    apply total_hom_ext
    · change _ = (a f).base ≫ (a g).base
      rw [base, C.map_comp, base, base]
    intro L _ _
    funext x
    apply inj l L
    rw [keep, X.comp, PolynomialIndexedPoints.map_comp, PolynomialIndexedPoints.map_comp,
      Function.comp_apply, Function.comp_apply, keep, keep]

/-- 係数変更は理論図式を変えず元の意味図式に作用する。 -/
def changeRing (b : R →+* S) (X : Row R B) : Row S B where
  model j := ((totalFunctor b).obj ((diagram X).obj j)).fiber
  act f := (totalFunctor b).map (X.act f)
  over f := (totalFunctor_base b _).trans (X.over f)
  unit j := by rw [X.unit]; exact (totalFunctor b).map_id _
  comp f g := by rw [X.comp, CategoryTheory.Functor.map_comp]

/-- 元の係数変更関手との接続。 -/
theorem changeRing_diagram (b : R →+* S) (X : Row R B) :
    diagram (changeRing b X) = diagram X ⋙ totalFunctor b := rfl

end SHIGURE.Transport.Constraint.Compatibility.Supported
