import Formal.SHIGURE.Part2.Quotient.RealizationQuotientEquivalence
import Formal.SHIGURE.Part2.Quotient.QuotientGroupIsomorphisms
import Formal.SHIGURE.Part2.Quotient.RankOnePresentationInputs
import Formal.SHIGURE.Part2.Quotient.RankOneEquationExamples

/-! # Actual rank-one quotient presentations

Example 6.8 follows from native group and coefficient-scheme isomorphisms.
The projective-line map retains its actual two-generator marking origin.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory
noncomputable section
universe u

/-- Cancellation of two actual inverse arrows is stable under
postcomposition in any bicategory. All three arrows remain abstract. -/
private def cancelInverseComposition {B : Type*} [Bicategory B] {A D E : B}
    (i : A ⟶ D) (j : D ⟶ A) (m : A ⟶ E) (e : i ≫ j ≅ 𝟙 A) :
    i ≫ (j ≫ m) ≅ m :=
  (Bicategory.associator i j m).symm ≪≫
    Bicategory.whiskerRightIso e m ≪≫ Bicategory.leftUnitor m

/-- The classifying stack is the quotient of the base point by the group. -/
def classifyingStack {S : Scheme.{u}} (G : Grp (Over S)) : SchemePF.{u} :=
  quotientPseudofunctor (pointAction G)

end
end SHIGURE.StackGeometry

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section
universe u

namespace Examples

/-- Example 6.8 uses the actual empty primitive signature already fixed
for the projective-line comparison in Example 6.6. -/
abbrev lineSignature := Marked.Examples.lineSignature.{u}

/-- The rank-one empty-Law realization stack of Example 6.8 is B G_m,
with the whole groupoid and its pullback coherence retained. -/
def lineClassifyingEquivalence (k : Type u) [CommRing k] : Bicategory.Equivalence
    (schemeRealizationCorePseudofunctor (Marked.Examples.lineLaws k) (fun _ => 1))
    (classifyingStack (generalLinearScheme (CommRingCat.of k) 1)) :=
  composeSchemePFEquivalences
    (realizationQuotientEquivalence (Marked.Examples.lineLaws k) (fun _ => 1))
    (quotientPresentationEquivalence (quotientPointPresentationIso
      (basedAction (Marked.Examples.lineLaws k) (fun _ => 1))
      (frameGroupConstantUniqueIso k (sig := Marked.Examples.lineSignature) 1).symm
      (lineBasedSchemePointIso k)))

/-- The projective-line map to B G_m is the two-generator marking-forgetful
map from Example 6.6, transported through the groupoid equivalence. -/
def projectiveLineToClassifying (k : Type u) [CommRing k] :
    (representedScheme (Marked.Examples.projectiveLine k)).StrongTrans
      (classifyingStack (generalLinearScheme (CommRingCat.of k) 1)) :=
  Pseudofunctor.StrongTrans.vcomp
    (representedSchemeMap (Marked.Examples.twoGeneratorLineIso k).inv)
    (Pseudofunctor.StrongTrans.vcomp
      (markingForget (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 2))
      (lineClassifyingEquivalence k).hom)

/-- The P¹-to-BG_m comparison remembers the concrete two-generator map. -/
def projectiveLineToClassifying_comparison (k : Type u) [CommRing k] : TransIso
    (Pseudofunctor.StrongTrans.vcomp
      (representedSchemeMap (Marked.Examples.twoGeneratorLineIso k).hom)
      (projectiveLineToClassifying k))
    (Pseudofunctor.StrongTrans.vcomp
      (markingForget (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 2))
      (lineClassifyingEquivalence k).hom) := by
  let i := representedSchemeMap (Marked.Examples.twoGeneratorLineIso k).hom
  let j := representedSchemeMap (Marked.Examples.twoGeneratorLineIso k).inv
  let m := Pseudofunctor.StrongTrans.vcomp
    (markingForget (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 2))
    (lineClassifyingEquivalence k).hom
  exact cancelInverseComposition (B := SchemePF.{u}) i j m
    (representedSchemeIsoRoundtrip (Marked.Examples.twoGeneratorLineIso k))

/-- Example 6.8 retains the nilpotent coefficient scheme in its quotient
stack and gives a natural equivalence of the full realization groupoids. -/
def squareZeroQuotientEquivalence (k : Type u) [CommRing k] : Bicategory.Equivalence
    (schemeRealizationCorePseudofunctor (squareZeroLaws k) (fun _ => 1))
    (quotientPseudofunctor (squareZeroAction k)) := by
  letI : Unique squareZeroSignature.SortType := inferInstanceAs (Unique PUnit.{u + 1})
  exact composeSchemePFEquivalences
    (realizationQuotientEquivalence (squareZeroLaws k) (fun _ => 1))
    (quotientPresentationEquivalence (quotientTrivialPresentationIso
      (basedAction (squareZeroLaws k) (fun _ => 1))
      (frameGroupConstantUniqueIso k (sig := squareZeroSignature) 1).symm
      (squareZeroBasedSchemeIso k) (squareZeroBasedAction_trivial k)))

end Examples

end
end SHIGURE.RealizationFamilies.Quotient
