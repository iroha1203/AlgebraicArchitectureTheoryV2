import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinPullback

/-! # Transporting all selected column maps to arbitrary test schemes

## Implementation notes

Probe each labelled carrier by its identity. Pull back that map
and then precompose by the given column. This procedure does not
assume that a local frame descends to the original base.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent.IndependentMarkedDiagram PolynomialCandidateNativePins

variable {X Y : Scheme.{u}} {A B C D : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (q : Y ⟶ X)

local notation "pull" => nativePolynomialPullback q

/-- Theorem 8.6. Read the column transformation of Definition 8.5
over a new test by using the identity of each actual sheaf carrier. -/
def testColumns (ι : ∀ M : X.Modules, Points M A → Points M B)
    (N : Y.Modules) (p : Points N ((pull).obj A)) : Points N ((pull).obj B) :=
  let x := ι (A.fiber.str.carrier p.1) ⟨p.1, 𝟙 _⟩
  ⟨x.1, p.2 ≫ (Scheme.Modules.pullback q).map x.2⟩

/-- Test map for Theorem 8.6. Precomposition changes the probing module while keeping the sort label
needed to compare carrier maps. -/
def preColumn {L M : X.Modules} (a : L ⟶ M) (p : Points M A) : Points L A :=
  ⟨p.1, a ≫ p.2⟩

/-- Naturality lemma for Theorem 8.6. Associativity of composition with the sheaf state map extends
the column calculation to arbitrary changes of test module. -/
theorem map_preColumn (f : A ⟶ B) {L M : X.Modules} (a : L ⟶ M) (p : Points M A) :
    PolynomialCandidateNativePins.map L f (preColumn a p) =
      preColumn a (PolynomialCandidateNativePins.map M f p) := by
  cases p
  simp only [preColumn, PolynomialCandidateNativePins.map, Category.assoc]

/-- Theorem 8.6. Composition on identity columns from Definition
8.5 determines composition on arbitrary pulled test columns. -/
theorem testColumns_comp (ι : ∀ M : X.Modules, Points M A → Points M B)
    (κ : ∀ M : X.Modules, Points M B → Points M C)
    (h : ∀ {L M : X.Modules} (a : L ⟶ M) (p : Points M B),
      κ L (preColumn a p) = preColumn a (κ M p))
    (N : Y.Modules) (p : Points N ((pull).obj A)) :
    testColumns q (fun M => κ M ∘ ι M) N p =
      testColumns q κ N (testColumns q ι N p) := by
  let x := ι (A.fiber.str.carrier p.1) ⟨p.1, 𝟙 _⟩
  have e := h x.2 ⟨x.1, 𝟙 _⟩
  simp only [preColumn, Category.comp_id] at e
  simp only [testColumns, Function.comp_apply]
  rw [show κ _ x = _ from e]
  simp only [Functor.map_comp, Category.assoc]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
