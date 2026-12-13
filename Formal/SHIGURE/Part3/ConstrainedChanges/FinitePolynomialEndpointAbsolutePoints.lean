import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRelativePoints
import Mathlib.CategoryTheory.HomCongr
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalCandidates
import Mathlib.Logic.Equiv.Sum

/-! # Absolute points retain the original whole candidate and all identifications

The base-changed candidate ring point is retained as data. Its induced scalar
structure supplies the relative matrix chart. The completed two point
equivalences and original coefficient naturality identify the resulting sum
with every independent original P diagram and every native identification of
its chosen endpoint with the fixed model over R after extension to S.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialIndexedEndpointMatrices

/-- Read a core isomorphism in the ambient category to separate the theory and state components of
the identification in Construction 8.8. -/
private def coreIsoEquiv {C : Type*} [Category C] (x y : Core C) :
    (x ≅ y) ≃ (x.of ≅ y.of) :=
  (Groupoid.isoEquivHom x y).trans
    { toFun := fun h => h.iso
      invFun := fun e => ⟨e⟩
      left_inv := fun h => by cases h; rfl
      right_inv := fun _ => rfl }

/-- Every original total endpoint isomorphism retains its whole original
theory isomorphism and its actual native state isomorphism. There is no
restriction to a chosen theory map and no finiteness assumption on this sum. -/
def endpointIsoByTheoryEquiv {R : Type u} [CommRing R]
    (X Y : TotalCategory (polynomialTotalSemantics R)) :
    (X ≅ Y) ≃
      Σ theoryIso : X.base ≅ Y.base,
        (X.fiber ≅ ((polynomialTotalSemantics R).map theoryIso.hom.op.toLoc).toFunctor.obj Y.fiber) :=
  (Equiv.sigmaFiberEquiv (fun e : X ≅ Y =>
    (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e)).symm.trans
      (Equiv.sigmaCongrRight (fun theoryIso => fixedTheoryEndpointEquiv theoryIso))

/-- For a functor out of a groupoid, remove the unique terminal coordinate to recover the record and
isomorphism of Construction 8.8. -/
private def endpointObjectsEquiv {C M : Type*} [Groupoid C] [Category M]
    (F : C ⥤ M) (a : M) : EndpointFiber F a ≃ Σ D : C, F.obj D ≅ a where
  toFun x := ⟨x.fst,x.iso⟩
  invFun x := endpointFiberObj F a x.1 x.2
  left_inv x := by
    rcases x with ⟨D,⟨p⟩,α⟩
    cases p
    rfl
  right_inv x := by rcases x with ⟨D,α⟩; rfl

/-- Construction 8.8's original whole finite-polynomial endpoint fiber
contains exactly all original diagrams, all external theory identifications,
and all corresponding native state isomorphisms. This is applied to the
actual P/Q/same/T readout, rather than to a supplied completeness certificate. -/
def wholeEndpointTheoryEquiv
    {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
    (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
    (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
    (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R))) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    EndpointFiber (FinitePolynomialConditional.endpoint (R := R) P Q same T edge side) a ≃
      Σ D : IndexedSemanticDiagram P (R := R),
        Σ theoryIso : ((FinitePolynomialConditional.endpoint (R := R) P Q same T edge side).obj D).of.base ≅ a.of.base,
          (((FinitePolynomialConditional.endpoint (R := R) P Q same T edge side).obj D).of.fiber ≅
            ((polynomialTotalSemantics R).map theoryIso.hom.op.toLoc).toFunctor.obj a.of.fiber) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact (endpointObjectsEquiv
    (FinitePolynomialConditional.endpoint (R := R) P Q same T edge side) a).trans
      (Equiv.sigmaCongrRight (fun D =>
        (coreIsoEquiv
          ((FinitePolynomialConditional.endpoint (R := R) P Q same T edge side).obj D) a).trans
          (endpointIsoByTheoryEquiv _ _)))

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine PolynomialTotalTerminals

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (a : TotalCategory (polynomialTotalSemantics R))

/-- The relation-free vertex signature in Definition 8.5 supplies the model assumption for each
external theory component. -/
local instance componentRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- Use the absence of partial operations at the chosen vertex in Definition 8.5 to pull the fixed
model back along a theory isomorphism. -/
local instance componentPartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Use the natural model category over the test algebra to append the interchange of Setting 7.1 in
each polynomial theory component. -/
local instance componentNaturalCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

/-- The actual fixed realization is extended by the original whole native
coefficient functor, with the owning interchange on every state map. -/
def extendedFixed : TotalCategory (polynomialTotalSemantics S) :=
  (polynomialTotalCoefficientFunctor (CommRingCat.ofHom (algebraMap R S))).obj a

/-- Each external theory component uses the actual native pullback of the
same original realization a_R. No endpoint-rank equality is assumed. -/
def theoryFixedModel (theoryIso : diagramPolynomialTheory P v ≅ a.base) :
    NaturalModels R (P.theory v) :=
  (polynomialCoefficientFamily.theoryPullback (CommRingCat.of R) theoryIso.hom).obj a.fiber

/-- Every external theory isomorphism labels its own finite affine chart.
This sum is retained even when the original theory-isomorphism set is infinite. -/
abbrev AllTheoryAbsolutePoint :=
  Σ theoryIso : diagramPolynomialTheory P v ≅ a.base,
    AbsolutePoint (R := R) (S := S) P v
      (theoryFixedModel P v a theoryIso).1 (theoryFixedModel P v a theoryIso).2

/-- The owning interchange χ identifies the generated fixed-model target
with the actual pullback of a_S, internally for every original theory component. -/
def theoryStatePointEquiv (theoryIso : diagramPolynomialTheory P v ≅ a.base) :
    AbsolutePoint (R := R) (S := S) P v
      (theoryFixedModel P v a theoryIso).1 (theoryFixedModel P v a theoryIso).2 ≃
      Σ D : SemanticDiagram P S,
        ((diagramTotalModel D v).fiber ≅
          ((polynomialTotalSemantics S).map theoryIso.hom.op.toLoc).toFunctor.obj
            (extendedFixed (S := S) a).fiber) :=
  (absolutePointEquiv (S := S) P v
    (theoryFixedModel P v a theoryIso).1 (theoryFixedModel P v a theoryIso).2).trans
      (Equiv.sigmaCongrRight (fun _ =>
        Iso.isoCongrRight
          ((polynomialCoefficientFamily.interchange
            (CommRingCat.ofHom (algebraMap R S)) theoryIso.hom).app a.fiber)))

/-- All chart points, including their original coefficient point and
external theory component, recover exactly every independent original diagram
and every whole native endpoint identification with the same a_S. -/
def allTheoryPointEquiv :
    AllTheoryAbsolutePoint (S := S) P v a ≃
      Σ D : SemanticDiagram P S, diagramTotalModel D v ≅ extendedFixed (S := S) a := by
  let state (D : SemanticDiagram P S) (theoryIso : diagramPolynomialTheory P v ≅ a.base) :=
    ((diagramTotalModel D v).fiber ≅
      ((polynomialTotalSemantics S).map theoryIso.hom.op.toLoc).toFunctor.obj
        (extendedFixed (S := S) a).fiber)
  let swap :
      (Σ theoryIso : diagramPolynomialTheory P v ≅ a.base, Σ D : SemanticDiagram P S, state D theoryIso) ≃
        Σ D : SemanticDiagram P S, Σ theoryIso : diagramPolynomialTheory P v ≅ a.base, state D theoryIso :=
    { toFun := fun x => ⟨x.2.1,x.1,x.2.2⟩
      invFun := fun x => ⟨x.2.1,x.1,x.2.2⟩
      left_inv := fun x => by rcases x with ⟨i,D,h⟩; rfl
      right_inv := fun x => by rcases x with ⟨D,i,h⟩; rfl }
  exact (Equiv.sigmaCongrRight (theoryStatePointEquiv (S := S) P v a)).trans
    (swap.trans (Equiv.sigmaCongrRight (fun D =>
      (endpointIsoByTheoryEquiv (diagramTotalModel D v) (extendedFixed (S := S) a)).symm)))

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
