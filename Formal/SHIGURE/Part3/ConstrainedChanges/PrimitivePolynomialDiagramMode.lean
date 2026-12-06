import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveTensorDiagramMode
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

/-- Independent original natural polynomial vertices, raw H and original fixed A/B data.
The equality fields impose precisely the whole original identity, composite and fixed-edge equations. -/
structure NaturalPolynomialFixedData where
  /-- Every shared vertex retains its original independent rank, structure and all Laws. -/
  vertex : J → NaturalModels R T.obj
  /-- Original primitive-preserving maps are supplied before constructing a functor. -/
  edge : ∀ {i l : J}, (i ⟶ l) → NaturalLinearPrimitiveChange (Interpretation.identity T.obj) (vertex i).2 (vertex l).2
  /-- The original identity H is the native identity on the whole original model. -/
  identity (i : J) : edge (𝟙 i) = NaturalModels.identity (vertex i)
  /-- Each composite uses the same original middle vertex. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    edge (f ≫ g) = NaturalModels.compose (A := vertex i) (B := vertex l) (C := vertex m) (edge f) (edge g)
  /-- Both original fixed maps and their inverse equations are retained as native model isomorphisms. -/
  fixedIso : ∀ q, vertex (ι.obj q) ≅ fixed.obj q
  /-- Every original fixed edge satisfies its full original primitive-map equation. -/
  fixedNaturality {q r : I} (f : q ⟶ r) :
    NaturalModels.compose (A := vertex (ι.obj q)) (B := vertex (ι.obj r)) (C := fixed.obj r)
      (edge (ι.map f)) (fixedIso r).hom =
    NaturalModels.compose (A := vertex (ι.obj q)) (B := fixed.obj q) (C := fixed.obj r)
      (fixedIso q).hom (fixed.map f)

namespace NaturalPolynomialFixedData
variable {R T ι fixed} (D : NaturalPolynomialFixedData R T ι fixed)

/-- Original H identity/composition equations generate the actual fixed-theory polynomial functor. -/
def toFunctor : J ⥤ NaturalModels R T.obj where
  obj := D.vertex
  map := D.edge
  map_id := D.identity
  map_comp := D.composition

/-- Original A/B and fixed-edge equations generate the actual complete fixed identification. -/
def identification : ι ⋙ D.toFunctor ≅ fixed :=
  NatIso.ofComponents D.fixedIso (fun f => D.fixedNaturality f)

/-- Evaluate all original fixed-theory data in the native polynomial completion groupoid. -/
def evaluate : DiagramCompletion ι fixed := diagramCompletionObj ι fixed D.toFunctor D.identification

end NaturalPolynomialFixedData

/-- The original fixed-theory polynomial objects with the actual composition of all comparisons. -/
abbrev NaturalPolynomialFixedCompletion :=
  InducedCategory (DiagramCompletion ι fixed) (fun D : NaturalPolynomialFixedData R T ι fixed => D.evaluate)

/-- Read every actual fixed-theory completion into all its original vertices, H and A/B components. -/
def readNaturalPolynomialFixedCompletion (D : DiagramCompletion ι fixed) :
    NaturalPolynomialFixedData R T ι fixed where
  vertex := D.fst.of.obj
  edge := D.fst.of.map
  identity := D.fst.of.map_id
  composition := D.fst.of.map_comp
  fixedIso q := (fixedIdentification ι fixed D).app q
  fixedNaturality f := (fixedIdentification ι fixed D).hom.naturality f

/-- Reading and evaluating returns the whole original actual diagram with its full fixed α. -/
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

/-- All actual fixed-theory polynomial completions are recovered from independently specified original H and A/B. -/
def naturalPolynomialFixedCompletionEquivalence :
    NaturalPolynomialFixedCompletion R T ι fixed ≌ DiagramCompletion ι fixed :=
  inducedDiagramRecoveryEquivalence (fun D : NaturalPolynomialFixedData R T ι fixed => D.evaluate)
    (readNaturalPolynomialFixedCompletion R T ι fixed)
    (fun D => eqToIso (evaluate_readNaturalPolynomialFixedCompletion R T ι fixed D))

namespace NaturalPolynomialFixedCompletion
variable {R T ι fixed}

/-- All independent original vertex isomorphisms and their complete edge and fixed-identification equations. -/
structure Comparison (D E : NaturalPolynomialFixedCompletion R T ι fixed) where
  /-- Each comparison retains both original primitive-preserving directions. -/
  vertexIso : ∀ i, D.vertex i ≅ E.vertex i
  /-- All original edges commute with their independent original vertex comparisons. -/
  edge {i l : J} (f : i ⟶ l) :
    NaturalModels.compose (A := D.vertex i) (B := D.vertex l) (C := E.vertex l) (D.edge f) (vertexIso l).hom =
    NaturalModels.compose (A := D.vertex i) (B := E.vertex i) (C := E.vertex l) (vertexIso i).hom (E.edge f)
  /-- The entire original fixed α equation holds at every fixed vertex. -/
  fixed (q : I) : (vertexIso (ι.obj q)).hom ≫ (E.fixedIso q).hom = (D.fixedIso q).hom

namespace Comparison
variable {D E : NaturalPolynomialFixedCompletion R T ι fixed}

/-- Independent original vertex comparison data determine the whole raw comparison. -/
@[ext] theorem ext {a b : Comparison D E} (same : ∀ i, a.vertexIso i = b.vertexIso i) : a = b := by
  have h := funext same
  cases a
  cases b
  cases h
  rfl

/-- Original vertex maps and all edge/fixed equations construct the whole actual completion comparison. -/
def toSemantic (a : Comparison D E) : D.evaluate ⟶ E.evaluate :=
  endpointFiberHom (diagramRestriction ι) (Core.mk fixed)
    (Core.isoMk (NatIso.ofComponents a.vertexIso (fun f => a.edge f))).hom (by
      apply Core.hom_ext
      apply NatTrans.ext
      funext q
      exact a.fixed q)

/-- Read every actual comparison into all original vertex maps and both sets of equations. -/
def ofSemantic (f : D.evaluate ⟶ E.evaluate) : Comparison D E where
  vertexIso i := f.fst.iso.app i
  edge g := f.fst.iso.hom.naturality g
  fixed q := by
    have h := endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) f
    exact congrArg (fun g : (diagramRestriction ι).obj (D.evaluate).fst ⟶ Core.mk fixed =>
      g.iso.hom.app q) h

/-- Every independent original vertex isomorphism survives the whole comparison round trip. -/
theorem ofSemantic_toSemantic (a : Comparison D E) : ofSemantic a.toSemantic = a :=
  ext (fun _ => rfl)

/-- Every arbitrary actual Hom is recovered whole, with its original fixed equation. -/
theorem toSemantic_ofSemantic (f : D.evaluate ⟶ E.evaluate) : (ofSemantic f).toSemantic = f := by
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · apply Core.hom_ext
    apply NatTrans.ext
    funext i
    rfl
  · exact Subsingleton.elim _ _

/-- Original comparison data classify all fixed-theory completion maps, including all their original components. -/
def homEquiv (D E : NaturalPolynomialFixedCompletion R T ι fixed) : Comparison D E ≃ (D ⟶ E) where
  toFun a := InducedCategory.homMk a.toSemantic
  invFun f := ofSemantic f.hom
  left_inv := ofSemantic_toSemantic
  right_inv f := InducedCategory.hom_ext (toSemantic_ofSemantic f.hom)

end Comparison
end NaturalPolynomialFixedCompletion
end NaturalFixed

section SheafFixed
variable (X : Scheme.{u}) (T : PolynomialTheory.{u})
  {J : Type j} [Category.{hj} J] {I : Type k} [Category.{hk} I]
  (ι : I ⥤ J) (fixed : I ⥤ LocallyFreePolynomialModels X T.obj)

/-- Independent original locally free vertices, raw sheaf H and fixed A/B, before building a functor. -/
structure SheafPolynomialFixedData where
  /-- Each shared vertex retains independent ranks, actual sheaf operations and all test Laws. -/
  vertex : J → LocallyFreePolynomialModels X T.obj
  /-- All original module-sheaf maps and their primitive equations are independently supplied. -/
  edge : ∀ {i l : J}, (i ⟶ l) → LocallyFreePolynomialModels.Hom (vertex i) (vertex l)
  /-- Identity retains the entire original module-sheaf carrier family. -/
  identity (i : J) : edge (𝟙 i) = LocallyFreePolynomialModels.Hom.id (vertex i)
  /-- Every composite uses precisely the original shared middle sheaf model. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    edge (f ≫ g) = LocallyFreePolynomialModels.Hom.comp
      (A := vertex i) (B := vertex l) (C := vertex m) (edge f) (edge g)
  /-- Every fixed vertex retains both original module-sheaf maps and both inverse equations. -/
  fixedIso : ∀ q, vertex (ι.obj q) ≅ fixed.obj q
  /-- All original fixed primitive squares hold on whole module-sheaf maps. -/
  fixedNaturality {q r : I} (f : q ⟶ r) :
    LocallyFreePolynomialModels.Hom.comp
      (A := vertex (ι.obj q)) (B := vertex (ι.obj r)) (C := fixed.obj r) (edge (ι.map f)) (fixedIso r).hom =
    LocallyFreePolynomialModels.Hom.comp
      (A := vertex (ι.obj q)) (B := fixed.obj q) (C := fixed.obj r) (fixedIso q).hom (fixed.map f)

namespace SheafPolynomialFixedData
variable {X T ι fixed} (D : SheafPolynomialFixedData X T ι fixed)

/-- All original H equations generate the actual degree-free fixed-theory sheaf diagram. -/
def toFunctor : J ⥤ LocallyFreePolynomialModels X T.obj where
  obj := D.vertex
  map := D.edge
  map_id := D.identity
  map_comp := D.composition

/-- The original fixed A/B and all their squares generate the full native fixed identification. -/
def identification : ι ⋙ D.toFunctor ≅ fixed :=
  NatIso.ofComponents D.fixedIso (fun f => D.fixedNaturality f)

/-- Evaluate independently supplied original sheaf data in the actual native completion groupoid. -/
def evaluate : DiagramCompletion ι fixed := diagramCompletionObj ι fixed D.toFunctor D.identification

end SheafPolynomialFixedData

/-- The original degree-free sheaf objects with the actual composition of all comparisons. -/
abbrev SheafPolynomialFixedCompletion :=
  InducedCategory (DiagramCompletion ι fixed) (fun D : SheafPolynomialFixedData X T ι fixed => D.evaluate)

/-- Read every actual fixed-theory completion into all its original vertices, H and A/B components. -/
def readSheafPolynomialFixedCompletion (D : DiagramCompletion ι fixed) :
    SheafPolynomialFixedData X T ι fixed where
  vertex := D.fst.of.obj
  edge := D.fst.of.map
  identity := D.fst.of.map_id
  composition := D.fst.of.map_comp
  fixedIso q := (fixedIdentification ι fixed D).app q
  fixedNaturality f := (fixedIdentification ι fixed D).hom.naturality f

/-- Reading and evaluating returns the whole original actual diagram with its full fixed α. -/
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

/-- All actual fixed-theory polynomial completions are recovered from independently specified original H and A/B. -/
def sheafPolynomialFixedCompletionEquivalence :
    SheafPolynomialFixedCompletion X T ι fixed ≌ DiagramCompletion ι fixed :=
  inducedDiagramRecoveryEquivalence (fun D : SheafPolynomialFixedData X T ι fixed => D.evaluate)
    (readSheafPolynomialFixedCompletion X T ι fixed)
    (fun D => eqToIso (evaluate_readSheafPolynomialFixedCompletion X T ι fixed D))

namespace SheafPolynomialFixedCompletion
variable {X T ι fixed}

/-- All independent original vertex isomorphisms and their complete edge and fixed-identification equations. -/
structure Comparison (D E : SheafPolynomialFixedCompletion X T ι fixed) where
  /-- Each comparison retains both original primitive-preserving directions. -/
  vertexIso : ∀ i, D.vertex i ≅ E.vertex i
  /-- All original edges commute with their independent original vertex comparisons. -/
  edge {i l : J} (f : i ⟶ l) :
    LocallyFreePolynomialModels.Hom.comp
      (A := D.vertex i) (B := D.vertex l) (C := E.vertex l) (D.edge f) (vertexIso l).hom =
    LocallyFreePolynomialModels.Hom.comp
      (A := D.vertex i) (B := E.vertex i) (C := E.vertex l) (vertexIso i).hom (E.edge f)
  /-- The entire original fixed α equation holds at every fixed vertex. -/
  fixed (q : I) : (vertexIso (ι.obj q)).hom ≫ (E.fixedIso q).hom = (D.fixedIso q).hom

namespace Comparison
variable {D E : SheafPolynomialFixedCompletion X T ι fixed}

/-- Independent original vertex comparison data determine the whole raw comparison. -/
@[ext] theorem ext {a b : Comparison D E} (same : ∀ i, a.vertexIso i = b.vertexIso i) : a = b := by
  have h := funext same
  cases a
  cases b
  cases h
  rfl

/-- Original vertex maps and all edge/fixed equations construct the whole actual completion comparison. -/
def toSemantic (a : Comparison D E) : D.evaluate ⟶ E.evaluate :=
  endpointFiberHom (diagramRestriction ι) (Core.mk fixed)
    (Core.isoMk (NatIso.ofComponents a.vertexIso (fun f => a.edge f))).hom (by
      apply Core.hom_ext
      apply NatTrans.ext
      funext q
      exact a.fixed q)

/-- Read every actual comparison into all original vertex maps and both sets of equations. -/
def ofSemantic (f : D.evaluate ⟶ E.evaluate) : Comparison D E where
  vertexIso i := f.fst.iso.app i
  edge g := f.fst.iso.hom.naturality g
  fixed q := by
    have h := endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) f
    exact congrArg (fun g : (diagramRestriction ι).obj (D.evaluate).fst ⟶ Core.mk fixed =>
      g.iso.hom.app q) h

/-- Every independent original vertex isomorphism survives the whole comparison round trip. -/
theorem ofSemantic_toSemantic (a : Comparison D E) : ofSemantic a.toSemantic = a :=
  ext (fun _ => rfl)

/-- Every arbitrary actual Hom is recovered whole, with its original fixed equation. -/
theorem toSemantic_ofSemantic (f : D.evaluate ⟶ E.evaluate) : (ofSemantic f).toSemantic = f := by
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · apply Core.hom_ext
    apply NatTrans.ext
    funext i
    rfl
  · exact Subsingleton.elim _ _

/-- Original comparison data classify all fixed-theory completion maps, including all their original components. -/
def homEquiv (D E : SheafPolynomialFixedCompletion X T ι fixed) : Comparison D E ≃ (D ⟶ E) where
  toFun a := InducedCategory.homMk a.toSemantic
  invFun f := ofSemantic f.hom
  left_inv := ofSemantic_toSemantic
  right_inv f := InducedCategory.hom_ext (toSemantic_ofSemantic f.hom)

end Comparison
end SheafPolynomialFixedCompletion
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
