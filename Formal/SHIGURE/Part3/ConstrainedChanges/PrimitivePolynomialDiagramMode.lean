import Formal.SHIGURE.Part3.ConstrainedChanges.NativePrimitiveFixedDiagramCompletion
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-! # Actual natural and locally free polynomial diagram completions

Theorem 8.12 is applied to the completed polynomial coefficient families.
Vertices retain their independent ranks, structures and Laws. Natural edges
are original all-algebra linear primitive changes; locally free edges retain
the original module-sheaf maps and all test-wise primitive equations. The
constructed row supplies the actual quotient action, unit and compositor.

Implementation notes: every original interpreted edge is classified by the
existing all-Hom equivalence. The total completion reader recovers arbitrary
actual diagrams, fixed identifications, theory isomorphisms and state
isomorphisms. Degree bounds remain separate from the actual model category.
-/

universe u j hj k hk
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SemanticChanges Opposite PolynomialRealizations
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The actual finite-free polynomial theory row at the original coefficient ring. -/
abbrev naturalPolynomialDiagramSemantics (R : CommRingCat.{u}) : TheorySemantics PolynomialTheory.{u} :=
  (polynomialRows.row R).toPseudoFunctor'

/-- The actual locally free polynomial theory row over the original scheme. -/
abbrev sheafPolynomialDiagramSemantics (X : Scheme.{u}) : TheorySemantics PolynomialTheory.{u} :=
  (LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'

section Natural
variable (R : CommRingCat.{u}) {J : Type j} [Category.{hj} J]
  (theories : J → PolynomialTheory.{u})
  (models : ∀ i, NaturalModels R (theories i).obj)
  (translations : ∀ {i l : J}, (i ⟶ l) → Interpretation (theories i).obj (theories l).obj)
  (maps : ∀ {i l : J} (f : i ⟶ l),
    NaturalLinearPrimitiveChange (translations f) (models i).2 (models l).2)

/-- Independent natural polynomial models and their original all-algebra H generate actual total data. -/
def naturalPolynomialPrimitiveDiagram :
    PrimitiveTotalDiagramData (J := J) (naturalPolynomialDiagramSemantics R) where
  theory := theories
  model := models
  translation f := ObjectProperty.homMk (Theory.ofInterpretation (translations f))
  state f := naturalChangeHomEquiv (translations f) (models _).2 (models _).2 (maps f)

/-- All original natural linear data, including their primitive conditions, survive reading any edge. -/
theorem naturalPolynomialPrimitiveDiagram_raw_edge {i l : J} (f : i ⟶ l) :
    (naturalChangeHomEquiv (translations f) (models i).2 (models l).2).symm
      ((naturalPolynomialPrimitiveDiagram R theories models translations maps).state f) = maps f :=
  (naturalChangeHomEquiv (translations f) (models i).2 (models l).2).symm_apply_apply (maps f)

/-- Every native Hom occurs, allowing arbitrary rectangular and noninvertible natural linear families. -/
theorem naturalPolynomialPrimitiveDiagram_all_states {i l : J} (f : i ⟶ l)
    (h : models i ⟶ (interpretationPullbackFunctor (translations f)).obj (models l)) :
    naturalChangeHomEquiv (translations f) (models i).2 (models l).2
      ((naturalChangeHomEquiv (translations f) (models i).2 (models l).2).symm h) = h :=
  (naturalChangeHomEquiv (translations f) (models i).2 (models l).2).apply_symm_apply h

/-- The entire original H is retained jointly on all coefficient algebras and all source sorts. -/
theorem naturalPolynomialPrimitiveDiagram_family {i l : J} (f : i ⟶ l) :
    ((naturalPolynomialPrimitiveDiagram R theories models translations maps).state f).val =
      (maps f).val := rfl

/-- Native point evaluation agrees with the original primitive comparison, including the whole interpreted target. -/
theorem naturalPolynomialPrimitiveDiagram_native {i l : J} (f : i ⟶ l)
    (K : Type u) [CommRing K] [Algebra R K] :
    ((naturalPolynomialPrimitiveDiagram R theories models translations maps).state f).realModelHom K ≫
        eqToHom ((models l).2.interpretationPullback_evaluate (translations f) K) =
      (maps f).toModelHom K :=
  (naturalChangeHomEquiv_native (translations f) (models i).2 (models l).2 (maps f) K).trans rfl

variable {I : Type k} [Category.{hk} I] (ι : I ⥤ J)
  (fixed : I ⥤ TotalCategory (naturalPolynomialDiagramSemantics R))

/-- The actual polynomial row's whole original completion presentation, with all λ/state comparisons.

The complete original-comparison round trip is the existing theorem
`primitiveTotalDiagramEvaluation_comparison_roundtrip (naturalPolynomialDiagramSemantics R) ι fixed`.
Its independent λ/state/edge/fixed data are classified by
`PrimitiveTotalCompletion.Comparison.homEquiv`. Every actual comparison is
recovered by `diagramEquivalence_actual_hom_roundtrip` for this constructed equivalence. -/
def naturalPolynomialPrimitiveCompletionEquivalence :
    PrimitiveTotalCompletion (naturalPolynomialDiagramSemantics R) ι fixed ≌ DiagramCompletion ι fixed :=
  primitiveTotalDiagramEvaluationEquivalence (naturalPolynomialDiagramSemantics R) ι fixed

/-- Reading any actual polynomial completion restores the whole object and its original fixed γ/state identification. -/
theorem naturalPolynomialPrimitiveCompletion_whole_recovery (D : DiagramCompletion ι fixed) :
    lawfulPrimitiveTotalCompletionEval (naturalPolynomialDiagramSemantics R) ι fixed
      (readPrimitiveTotalCompletion (naturalPolynomialDiagramSemantics R) ι fixed D) = D :=
  evaluate_readPrimitiveTotalCompletion (naturalPolynomialDiagramSemantics R) ι fixed D


end Natural

section Sheaf
variable (X : Scheme.{u}) {J : Type j} [Category.{hj} J]
  (theories : J → PolynomialTheory.{u})
  (models : ∀ i, LocallyFreePolynomialModels X (theories i).obj)
  (translations : ∀ {i l : J}, (i ⟶ l) → Interpretation (theories i).obj (theories l).obj)
  (maps : ∀ {i l : J} (f : i ⟶ l),
    LocallyFreePolynomialModels.Hom (models i) ((models l).interpretationPullback (translations f)))

/-- Every degree-free locally free vertex and all original module-sheaf H give native polynomial total data. -/
def sheafPolynomialPrimitiveDiagram :
    PrimitiveTotalDiagramData (J := J) (sheafPolynomialDiagramSemantics X) where
  theory := theories
  model := models
  translation f := ObjectProperty.homMk (Theory.ofInterpretation (translations f))
  state f := maps f

/-- All raw sheaf components, total-operation equations and quantity equations are retained whole. -/
theorem sheafPolynomialPrimitiveDiagram_raw_edge {i l : J} (f : i ⟶ l) :
    (sheafPolynomialPrimitiveDiagram X theories models translations maps).state f = maps f := rfl

/-- The original H is a whole module-sheaf morphism at every source sort, on every open. -/
theorem sheafPolynomialPrimitiveDiagram_onSort {i l : J} (f : i ⟶ l) :
    ((sheafPolynomialPrimitiveDiagram X theories models translations maps).state f).onSort =
      (maps f).onSort := rfl

/-- Every actual native sheaf Hom is determined by those original maps, without a chosen degree bound. -/
theorem sheafPolynomialPrimitiveDiagram_all_states {i l : J} (f : i ⟶ l)
    (h : models i ⟶ (models l).interpretationPullback (translations f)) :
    (show LocallyFreePolynomialModels.Hom (models i)
      ((models l).interpretationPullback (translations f)) from h) = h := rfl

variable {I : Type k} [Category.{hk} I] (ι : I ⥤ J)
  (fixed : I ⥤ TotalCategory (sheafPolynomialDiagramSemantics X))

/-- All original sheaf polynomial completions and comparisons present the actual degree-free native completion groupoid.

The existing whole-comparison theorem is
`primitiveTotalDiagramEvaluation_comparison_roundtrip (sheafPolynomialDiagramSemantics X) ι fixed`.
`PrimitiveTotalCompletion.Comparison.homEquiv` recovers all independent original
λ/state data and every edge/fixed κ-square. The opposite whole-Hom round trip is
`diagramEquivalence_actual_hom_roundtrip` for this constructed actual equivalence. -/
def sheafPolynomialPrimitiveCompletionEquivalence :
    PrimitiveTotalCompletion (sheafPolynomialDiagramSemantics X) ι fixed ≌ DiagramCompletion ι fixed :=
  primitiveTotalDiagramEvaluationEquivalence (sheafPolynomialDiagramSemantics X) ι fixed

/-- Every actual locally free completion is restored whole, including all original fixed identifications. -/
theorem sheafPolynomialPrimitiveCompletion_whole_recovery (D : DiagramCompletion ι fixed) :
    lawfulPrimitiveTotalCompletionEval (sheafPolynomialDiagramSemantics X) ι fixed
      (readPrimitiveTotalCompletion (sheafPolynomialDiagramSemantics X) ι fixed D) = D :=
  evaluate_readPrimitiveTotalCompletion (sheafPolynomialDiagramSemantics X) ι fixed D


end Sheaf

section BoundedSheafReadout
variable {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
  {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
  (i : Interpretation S.obj T.obj) (A : SheafPolynomialModel X S.obj m d)
  (B : SheafPolynomialModel X T.obj n e)

/-- The original bounded polynomial H enters the same unrestricted actual row, retaining all native components. -/
def boundedSheafPolynomialPrimitiveEdge (H : SheafPolynomialChange i A B) :
    (⟨S, LocallyFreePolynomialModels.ofBounded A⟩ :
      TotalCategory (sheafPolynomialDiagramSemantics X)) ⟶
    (⟨T, LocallyFreePolynomialModels.ofBounded B⟩ : TotalCategory (sheafPolynomialDiagramSemantics X)) :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation i),
    LocallyFreePolynomialModels.boundedChangeHomEquiv i A B H⟩

/-- Reading a bounded original edge after actual totalization returns its whole original module-sheaf data. -/
theorem boundedSheafPolynomialPrimitiveEdge_raw_recovery (H : SheafPolynomialChange i A B) :
    (LocallyFreePolynomialModels.boundedChangeHomEquiv i A B).symm
      (boundedSheafPolynomialPrimitiveEdge i A B H).fiber = H :=
  (LocallyFreePolynomialModels.boundedChangeHomEquiv i A B).symm_apply_apply H

/-- Every actual Hom between those original bounded endpoints is covered by the same original raw classifier. -/
theorem boundedSheafPolynomialPrimitiveEdge_all_states
    (H : LocallyFreePolynomialModels.ofBounded A ⟶
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback i) :
    (boundedSheafPolynomialPrimitiveEdge i A B
      ((LocallyFreePolynomialModels.boundedChangeHomEquiv i A B).symm H)).fiber = H :=
  (LocallyFreePolynomialModels.boundedChangeHomEquiv i A B).apply_symm_apply H

end BoundedSheafReadout

section NaturalFixed
variable (R : CommRingCat.{u}) (T : PolynomialTheory.{u})
  {J : Type j} [Category.{hj} J] {I : Type k} [Category.{hk} I]
  (ι : I ⥤ J) (fixed : I ⥤ NaturalModels R T.obj)

/-- The original fixed-theory primitive Hom is exactly the native Hom, with all of its original conditions. -/
def naturalPolynomialFixedHomEquiv (A B : NaturalModels R T.obj) :
    NaturalLinearPrimitiveChange (Interpretation.identity T.obj) A.2 B.2 ≃ (A ⟶ B) := Equiv.refl _

/-- Independent original natural polynomial vertices, primitive H and fixed A/B; diagram Laws are separate. -/
abbrev NaturalPolynomialFixedData :=
  NativePrimitiveFixedData (C := NaturalModels R T.obj) (fun A B : NaturalModels R T.obj => NaturalLinearPrimitiveChange (Interpretation.identity T.obj) A.2 B.2) ι fixed

namespace NaturalPolynomialFixedData
variable {R T ι fixed}

/-- Original identity, composition and fixed-edge equations, separately imposed on raw polynomial data. -/
abbrev Laws (D : NaturalPolynomialFixedData R T ι fixed) : Prop :=
  NativePrimitiveFixedData.Laws (naturalPolynomialFixedHomEquiv R T) D

/-- Generate the actual native diagram from independent primitive data and its original Laws. -/
abbrev toFunctor (D : NaturalPolynomialFixedData R T ι fixed) (law : D.Laws) :=
  NativePrimitiveFixedData.toFunctor (naturalPolynomialFixedHomEquiv R T) D law

/-- Original fixed A/B and the fixed-edge equations generate the full native identification. -/
abbrev identification (D : NaturalPolynomialFixedData R T ι fixed) (law : D.Laws) :=
  NativePrimitiveFixedData.identification (naturalPolynomialFixedHomEquiv R T) D law

/-- Evaluate the independently supplied native polynomial data after proving its separate diagram Laws. -/
abbrev evaluate (D : NaturalPolynomialFixedData R T ι fixed) (law : D.Laws) :=
  NativePrimitiveFixedData.evaluate (naturalPolynomialFixedHomEquiv R T) D law

end NaturalPolynomialFixedData

/-- All original native polynomial packets satisfying their separately stated Laws, with every actual comparison. -/
abbrev NaturalPolynomialFixedCompletion :=
  NativePrimitiveFixedCompletion (C := NaturalModels R T.obj) (fun A B : NaturalModels R T.obj => NaturalLinearPrimitiveChange (Interpretation.identity T.obj) A.2 B.2)
    (naturalPolynomialFixedHomEquiv R T) ι fixed

namespace NaturalPolynomialFixedCompletion
variable {R T ι fixed}

/-- Read the independently supplied original model at a shared vertex of a lawful packet. -/
abbrev vertex (D : NaturalPolynomialFixedCompletion R T ι fixed) := D.val.vertex

/-- Read the whole original primitive H, including every original preservation condition. -/
abbrev edge (D : NaturalPolynomialFixedCompletion R T ι fixed) {i l : J} (f : i ⟶ l) := D.val.edge f

/-- Read both original fixed model maps and their inverse equations. -/
abbrev fixedIso (D : NaturalPolynomialFixedCompletion R T ι fixed) := D.val.fixedIso

/-- The actual native evaluation of a lawful original polynomial packet. -/
abbrev evaluate (D : NaturalPolynomialFixedCompletion R T ι fixed) :=
  nativePrimitiveFixedEval _ (naturalPolynomialFixedHomEquiv R T) ι fixed D

/-- The separate identity Law retains precisely the original native identity family. -/
theorem identity (D : NaturalPolynomialFixedCompletion R T ι fixed) (i : J) :
    D.edge (𝟙 i) = NaturalModels.identity (D.vertex i) := D.property.identity i

/-- The separate composition Law uses the original shared middle model and all primitive preservation conditions. -/
theorem composition (D : NaturalPolynomialFixedCompletion R T ι fixed)
    {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    D.edge (f ≫ g) = NaturalModels.compose (A := D.vertex i) (B := D.vertex l) (C := D.vertex m) (D.edge f) (D.edge g) :=
  D.property.composition f g

/-- Independent original vertex isomorphisms and every edge/fixed equation classify native polynomial comparisons. -/
abbrev Comparison (D E : NaturalPolynomialFixedCompletion R T ι fixed) :=
  NativePrimitiveFixedCompletion.Comparison D E

namespace Comparison

/-- All original polynomial comparison packets correspond to every actual native Hom in both directions. -/
abbrev homEquiv (D E : NaturalPolynomialFixedCompletion R T ι fixed) : Comparison D E ≃ (D ⟶ E) :=
  NativePrimitiveFixedCompletion.Comparison.homEquiv D E

end Comparison
end NaturalPolynomialFixedCompletion

/-- Read every actual native fixed-theory completion and prove all of its original diagram Laws. -/
def readNaturalPolynomialFixedCompletion (D : DiagramCompletion ι fixed) :
    NaturalPolynomialFixedCompletion R T ι fixed :=
  readNativePrimitiveFixedCompletion _ (naturalPolynomialFixedHomEquiv R T) ι fixed D

/-- The complete original native completion is restored with its whole fixed identification. -/
theorem evaluate_readNaturalPolynomialFixedCompletion (D : DiagramCompletion ι fixed) :
    (readNaturalPolynomialFixedCompletion R T ι fixed D).evaluate = D := by
  rcases D with ⟨⟨D⟩, ⟨⟨⟩⟩, α⟩
  apply congrArg (fun β : (diagramRestriction ι).obj (Core.mk D) ≅ Core.mk fixed =>
    (⟨Core.mk D, Discrete.mk PUnit.unit, β⟩ : DiagramCompletion ι fixed))
  apply Iso.ext
  apply Core.hom_ext
  apply NatTrans.ext
  funext q
  rfl

/-- All native polynomial completions are presented by independent raw data with their separately proved Laws. -/
def naturalPolynomialFixedCompletionEquivalence :
    NaturalPolynomialFixedCompletion R T ι fixed ≌ DiagramCompletion ι fixed :=
  nativePrimitiveFixedCompletionEquivalence _ (naturalPolynomialFixedHomEquiv R T) ι fixed

end NaturalFixed

section SheafFixed
variable (X : Scheme.{u}) (T : PolynomialTheory.{u})
  {J : Type j} [Category.{hj} J] {I : Type k} [Category.{hk} I]
  (ι : I ⥤ J) (fixed : I ⥤ LocallyFreePolynomialModels X T.obj)

/-- The original fixed-theory primitive Hom is exactly the native Hom, with all of its original conditions. -/
def sheafPolynomialFixedHomEquiv (A B : LocallyFreePolynomialModels X T.obj) :
    LocallyFreePolynomialModels.Hom A B ≃ (A ⟶ B) := Equiv.refl _

/-- Independent original sheaf polynomial vertices, primitive H and fixed A/B; diagram Laws are separate. -/
abbrev SheafPolynomialFixedData :=
  NativePrimitiveFixedData (C := LocallyFreePolynomialModels X T.obj) (fun A B : LocallyFreePolynomialModels X T.obj => LocallyFreePolynomialModels.Hom A B) ι fixed

namespace SheafPolynomialFixedData
variable {X T ι fixed}

/-- Original identity, composition and fixed-edge equations, separately imposed on raw polynomial data. -/
abbrev Laws (D : SheafPolynomialFixedData X T ι fixed) : Prop :=
  NativePrimitiveFixedData.Laws (sheafPolynomialFixedHomEquiv X T) D

/-- Generate the actual native diagram from independent primitive data and its original Laws. -/
abbrev toFunctor (D : SheafPolynomialFixedData X T ι fixed) (law : D.Laws) :=
  NativePrimitiveFixedData.toFunctor (sheafPolynomialFixedHomEquiv X T) D law

/-- Original fixed A/B and the fixed-edge equations generate the full native identification. -/
abbrev identification (D : SheafPolynomialFixedData X T ι fixed) (law : D.Laws) :=
  NativePrimitiveFixedData.identification (sheafPolynomialFixedHomEquiv X T) D law

/-- Evaluate the independently supplied native polynomial data after proving its separate diagram Laws. -/
abbrev evaluate (D : SheafPolynomialFixedData X T ι fixed) (law : D.Laws) :=
  NativePrimitiveFixedData.evaluate (sheafPolynomialFixedHomEquiv X T) D law

end SheafPolynomialFixedData

/-- All original native polynomial packets satisfying their separately stated Laws, with every actual comparison. -/
abbrev SheafPolynomialFixedCompletion :=
  NativePrimitiveFixedCompletion (C := LocallyFreePolynomialModels X T.obj) (fun A B : LocallyFreePolynomialModels X T.obj => LocallyFreePolynomialModels.Hom A B)
    (sheafPolynomialFixedHomEquiv X T) ι fixed

namespace SheafPolynomialFixedCompletion
variable {X T ι fixed}

/-- Read the independently supplied original model at a shared vertex of a lawful packet. -/
abbrev vertex (D : SheafPolynomialFixedCompletion X T ι fixed) := D.val.vertex

/-- Read the whole original primitive H, including every original preservation condition. -/
abbrev edge (D : SheafPolynomialFixedCompletion X T ι fixed) {i l : J} (f : i ⟶ l) := D.val.edge f

/-- Read both original fixed model maps and their inverse equations. -/
abbrev fixedIso (D : SheafPolynomialFixedCompletion X T ι fixed) := D.val.fixedIso

/-- The actual native evaluation of a lawful original polynomial packet. -/
abbrev evaluate (D : SheafPolynomialFixedCompletion X T ι fixed) :=
  nativePrimitiveFixedEval _ (sheafPolynomialFixedHomEquiv X T) ι fixed D

/-- The separate identity Law retains precisely the original native identity family. -/
theorem identity (D : SheafPolynomialFixedCompletion X T ι fixed) (i : J) :
    D.edge (𝟙 i) = LocallyFreePolynomialModels.Hom.id (D.vertex i) := D.property.identity i

/-- The separate composition Law uses the original shared middle model and all primitive preservation conditions. -/
theorem composition (D : SheafPolynomialFixedCompletion X T ι fixed)
    {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    D.edge (f ≫ g) = LocallyFreePolynomialModels.Hom.comp (A := D.vertex i) (B := D.vertex l) (C := D.vertex m) (D.edge f) (D.edge g) :=
  D.property.composition f g

/-- Independent original vertex isomorphisms and every edge/fixed equation classify native polynomial comparisons. -/
abbrev Comparison (D E : SheafPolynomialFixedCompletion X T ι fixed) :=
  NativePrimitiveFixedCompletion.Comparison D E

namespace Comparison

/-- All original polynomial comparison packets correspond to every actual native Hom in both directions. -/
abbrev homEquiv (D E : SheafPolynomialFixedCompletion X T ι fixed) : Comparison D E ≃ (D ⟶ E) :=
  NativePrimitiveFixedCompletion.Comparison.homEquiv D E

end Comparison
end SheafPolynomialFixedCompletion

/-- Read every actual native fixed-theory completion and prove all of its original diagram Laws. -/
def readSheafPolynomialFixedCompletion (D : DiagramCompletion ι fixed) :
    SheafPolynomialFixedCompletion X T ι fixed :=
  readNativePrimitiveFixedCompletion _ (sheafPolynomialFixedHomEquiv X T) ι fixed D

/-- The complete original native completion is restored with its whole fixed identification. -/
theorem evaluate_readSheafPolynomialFixedCompletion (D : DiagramCompletion ι fixed) :
    (readSheafPolynomialFixedCompletion X T ι fixed D).evaluate = D := by
  rcases D with ⟨⟨D⟩, ⟨⟨⟩⟩, α⟩
  apply congrArg (fun β : (diagramRestriction ι).obj (Core.mk D) ≅ Core.mk fixed =>
    (⟨Core.mk D, Discrete.mk PUnit.unit, β⟩ : DiagramCompletion ι fixed))
  apply Iso.ext
  apply Core.hom_ext
  apply NatTrans.ext
  funext q
  rfl

/-- All native polynomial completions are presented by independent raw data with their separately proved Laws. -/
def sheafPolynomialFixedCompletionEquivalence :
    SheafPolynomialFixedCompletion X T ι fixed ≌ DiagramCompletion ι fixed :=
  nativePrimitiveFixedCompletionEquivalence _ (sheafPolynomialFixedHomEquiv X T) ι fixed

end SheafFixed
section FixedFiberInclusions
variable (R : CommRingCat.{u}) (X : Scheme.{u}) (T : PolynomialTheory.{u})

/-- Native fixed-theory polynomial maps enter the actual total row through its original η. -/
def naturalPolynomialFixedInclusion :
    NaturalModels R T.obj ⥤ TotalCategory (naturalPolynomialDiagramSemantics R) :=
  Pseudofunctor.CoGrothendieck.ι (naturalPolynomialDiagramSemantics R) T

/-- The total image keeps precisely the original natural H followed by the actual theory unit. -/
theorem naturalPolynomialFixedInclusion_state {A B : NaturalModels R T.obj} (h : A ⟶ B) :
    ((naturalPolynomialFixedInclusion R T).map h).fiber =
      h ≫ (polynomialCoefficientFamily.theoryUnit R T).hom.app B := rfl

/-- The inverse unit recovers every original fixed-theory natural H from its total image. -/
theorem naturalPolynomialFixedInclusion_state_recovery {A B : NaturalModels R T.obj} (h : A ⟶ B) :
    ((naturalPolynomialFixedInclusion R T).map h).fiber ≫
        (polynomialCoefficientFamily.theoryUnit R T).inv.app B = h := by
  rw [naturalPolynomialFixedInclusion_state, Category.assoc, Iso.hom_inv_id_app]
  change (h ≫ (𝟙 B : B ⟶ B) : A ⟶ B) = h
  exact Category.comp_id h

/-- Native locally free polynomial maps enter the same actual total row using its native η. -/
def sheafPolynomialFixedInclusion :
    LocallyFreePolynomialModels X T.obj ⥤ TotalCategory (sheafPolynomialDiagramSemantics X) :=
  Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics X) T

/-- Every original module-sheaf H is retained before the actual native theory unit. -/
theorem sheafPolynomialFixedInclusion_state {A B : LocallyFreePolynomialModels X T.obj} (h : A ⟶ B) :
    ((sheafPolynomialFixedInclusion X T).map h).fiber =
      h ≫ (LocallyFreePolynomialModels.schemeCoefficientFamily.theoryUnit (op X) T).hom.app B := rfl

/-- The native inverse unit recovers the entire original sheaf map, including every primitive condition. -/
theorem sheafPolynomialFixedInclusion_state_recovery {A B : LocallyFreePolynomialModels X T.obj} (h : A ⟶ B) :
    ((sheafPolynomialFixedInclusion X T).map h).fiber ≫
        (LocallyFreePolynomialModels.schemeCoefficientFamily.theoryUnit (op X) T).inv.app B = h := by
  rw [sheafPolynomialFixedInclusion_state, Category.assoc, Iso.hom_inv_id_app]
  change (h ≫ (𝟙 B : B ⟶ B) : A ⟶ B) = h
  exact Category.comp_id h

end FixedFiberInclusions

end SHIGURE.ConstrainedChanges
