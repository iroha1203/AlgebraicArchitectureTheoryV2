import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAffineEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateChartNaturality

/-! # Relative charts for the original native endpoint isomorphisms -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

/-- Transport only preservation along equality of fixed-rank models. -/
private def reindexModelHom {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m n : T.signature.SortType → ℕ}
    {A A' : NaturalModel S T m} {B B' : NaturalModel S T n}
    (sourceSame : A = A') (targetSame : B = B')
    (h : NaturalModels.Hom ⟨m,A⟩ ⟨n,B⟩) :
    NaturalModels.Hom ⟨m,A'⟩ ⟨n,B'⟩ := by
  refine ⟨h.val, ?_⟩
  cases sourceSame
  cases targetSame
  exact h.property

/-- For Corollary 8.9, transport preservation along equalities of fixed-rank models of a total
polynomial theory, keeping both state maps. -/
private def reindexModelIso {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m n : T.signature.SortType → ℕ}
    {A A' : NaturalModel S T m} {B B' : NaturalModel S T n}
    (sourceSame : A = A') (targetSame : B = B')
    (α : (⟨m,A⟩ : NaturalModels S T) ≅ ⟨n,B⟩) :
    (⟨m,A'⟩ : NaturalModels S T) ≅ ⟨n,B'⟩ where
  hom := reindexModelHom sourceSame targetSame α.hom
  inv := reindexModelHom targetSame sourceSame α.inv
  hom_inv_id := by
    cases sourceSame
    cases targetSame
    exact α.hom_inv_id
  inv_hom_id := by
    cases sourceSame
    cases targetSame
    exact α.inv_hom_id

/-- Reindex the original model isomorphism while retaining the original
state families in its forward and reverse arrows. -/
def modelIsoReindex {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m n : T.signature.SortType → ℕ}
    (A A' : NaturalModel S T m) (B B' : NaturalModel S T n)
    (sourceSame : A = A') (targetSame : B = B') :
    ((⟨m,A⟩ : NaturalModels S T) ≅ ⟨n,B⟩) ≃
      ((⟨m,A'⟩ : NaturalModels S T) ≅ ⟨n,B'⟩) where
  toFun := reindexModelIso sourceSame targetSame
  invFun := reindexModelIso sourceSame.symm targetSame.symm
  left_inv α := by
    apply Iso.ext
    exact Subtype.ext rfl
  right_inv α := by
    apply Iso.ext
    exact Subtype.ext rfl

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

/-- For Corollary 8.9, naturality of the candidate models along the coefficient point rewrites
the chart source as the vertex model of the recovered diagram. -/
theorem relativeSourceSame (f : BaseRing (R := R) P →ₐ[R] S) :
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    pointSourceModel (R := R) (S := S) P v = (semanticPointEquiv (R := R) P f).models v := by
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  exact (@ringPointSemanticEquiv_models_natural
    k (BaseRing (R := R) P) S inferInstance inferInstance inferInstance
    inferInstance inferInstance P (f.restrictScalars k)
    (Algebra.TensorProduct.includeRight : P.chart.CoordinateRing →ₐ[k] BaseRing (R := R) P) v).symm

omit [Algebra k S] [IsScalarTower k R S] in
/-- For Construction 8.8, the coefficient point is an `R`-algebra map. Composition of base
changes reduces the chart target to the fixed model extended directly to `S`. -/
theorem relativeTargetSame (f : BaseRing (R := R) P →ₐ[R] S) :
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    pointTargetModel (S := S) P v n B = B.baseChange (algebraMap R S) := by
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  change (B.baseChange (R' := BaseRing (R := R) P)
    (algebraMap R (BaseRing (R := R) P))).baseChange f.toRingHom = _
  rw [NaturalModel.baseChange_comp B]
  apply congrArg B.baseChange
  exact RingHom.ext (fun r => f.commutes r)

/-- For Corollary 8.9, the source and target equalities at a coefficient point transport
endpoint isomorphisms to the recovered diagram with both state maps unchanged. -/
def relativeEndpointReindex (f : BaseRing (R := R) P →ₐ[R] S) :
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    NativeEndpointIso P v n B (S := S) ≃
      SemanticEndpointIso P v n B (semanticPointEquiv (R := R) P f) := by
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  exact modelIsoReindex
    (pointSourceModel (R := R) (S := S) P v)
    ((semanticPointEquiv (R := R) P f).models v)
    (pointTargetModel (S := S) P v n B) (B.baseChange (algebraMap R S))
    (relativeSourceSame P v f) (relativeTargetSame P v n B f)

/-- Both source and fixed-target equalities follow from the original coefficient maps. -/
def relativePointEquiv (f : BaseRing (R := R) P →ₐ[R] S) :
    RelativePoint P v n B f ≃
      SemanticEndpointIso P v n B (semanticPointEquiv (R := R) P f) := by
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  exact (pointIsoEquiv P v n B).trans (relativeEndpointReindex P v n B f)

/-- The coefficient point and matrix point recover every independent
whole P diagram and every full native endpoint identification, with both
round trips inherited from the two proved original point equivalences. -/
def absolutePointEquiv :
    AbsolutePoint (R := R) (S := S) P v n B ≃ SemanticEndpointObject (S := S) P v n B :=
  Equiv.sigmaCongr (semanticPointEquiv (R := R) P) (relativePointEquiv P v n B)

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
