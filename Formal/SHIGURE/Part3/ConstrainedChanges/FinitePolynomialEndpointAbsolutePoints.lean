import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAffineEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateChartNaturality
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

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

/-- Reindex fixed-rank model isomorphisms on abstract original models
before substituting a concrete universal diagram. This is equality transport
in the existing category, with no additional mathematical premise. -/
private def modelIsoReindex {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m n : T.signature.SortType → ℕ}
    (A A' : NaturalModel S T m) (B B' : NaturalModel S T n)
    (sourceSame : A = A') (targetSame : B = B') :
    ((⟨m,A⟩ : NaturalModels S T) ≅ ⟨n,B⟩) ≃
      ((⟨m,A'⟩ : NaturalModels S T) ≅ ⟨n,B'⟩) := by
  cases sourceSame
  cases targetSame
  exact Equiv.refl _

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (n : (P.signature v).SortType → ℕ) (B : NaturalModel R (P.theory v) n)

/-- The original endpoint theory uses its original absence of relation symbols. -/
local instance endpointRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v

/-- The original endpoint theory uses its original absence of partial symbols. -/
local instance endpointPartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- All native isomorphisms use the existing owning category dictionary. -/
local instance endpointNaturalCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

/-- The coordinate ring point and all matrix entries belong to the same
tuple. The coefficient algebra on S is induced by that original ring point. -/
abbrev RelativePoint (f : BaseRing (R := R) P →ₐ[R] S) :=
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  (chart (R := R) P v n B).Point (R := S)

/-- Every original whole-candidate coefficient point is retained, together
with the full rectangular endpoint-identification coordinates over it. -/
abbrev AbsolutePoint := Σ f : BaseRing (R := R) P →ₐ[R] S, RelativePoint P v n B f

/-- The whole original endpoint isomorphism at an independent semantic
diagram is typed before inserting any concrete coordinate-ring point. -/
abbrev SemanticEndpointIso (D : SemanticDiagram P S) :=
  ((⟨P.rank v,D.models v⟩ : NaturalModels S (P.theory v)) ≅
    ⟨n,B.baseChange (algebraMap R S)⟩)

/-- The independent semantic endpoint data uses every original P diagram
and its full native endpoint isomorphism with the same fixed model over R. -/
abbrev SemanticEndpointObject :=
  Σ D : SemanticDiagram P S, SemanticEndpointIso P v n B D

/-- Both source and fixed-target equalities are derived internally from the
actual original coefficient maps; they are not supplied endpoint premises. -/
def relativePointEquiv (f : BaseRing (R := R) P →ₐ[R] S) :
    RelativePoint P v n B f ≃
      SemanticEndpointIso P v n B (semanticPointEquiv (R := R) P f) := by
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  have natural := @ringPointSemanticEquiv_models_natural
    k (BaseRing (R := R) P) S inferInstance inferInstance inferInstance
    inferInstance inferInstance P (f.restrictScalars k)
    (Algebra.TensorProduct.includeRight : P.chart.CoordinateRing →ₐ[k] BaseRing (R := R) P) v
  have sourceSame : pointSourceModel (R := R) (S := S) P v =
      (semanticPointEquiv (R := R) P f).models v := natural.symm
  have targetSame : pointTargetModel (S := S) P v n B = B.baseChange (algebraMap R S) := by
    change (B.baseChange (R' := BaseRing (R := R) P)
      (algebraMap R (BaseRing (R := R) P))).baseChange f.toRingHom = _
    rw [NaturalModel.baseChange_comp]
    apply congrArg B.baseChange
    exact RingHom.ext (fun r => f.commutes r)
  exact (pointIsoEquiv P v n B).trans
    (modelIsoReindex
      (pointSourceModel (R := R) (S := S) P v)
      ((semanticPointEquiv (R := R) P f).models v)
      (pointTargetModel (S := S) P v n B) (B.baseChange (algebraMap R S))
      sourceSame targetSame)


/-- The coefficient point and matrix point recover every independent
whole P diagram and every full native endpoint identification, with both
round trips inherited from the two proved original point equivalences. -/
def absolutePointEquiv :
    AbsolutePoint (R := R) (S := S) P v n B ≃ SemanticEndpointObject (S := S) P v n B :=
  Equiv.sigmaCongr (semanticPointEquiv (R := R) P) (relativePointEquiv P v n B)

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialIndexedEndpointMatrices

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

local instance componentRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
local instance componentPartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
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
