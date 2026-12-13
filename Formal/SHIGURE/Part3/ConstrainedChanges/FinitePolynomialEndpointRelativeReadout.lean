import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRelativePoints

/-! # The complete state map in the original relative endpoint chart -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

/-- Extract the forward linear family of a model isomorphism at fixed ranks to check that reindexing
in Corollary 8.9 preserves it. -/
private def modelIsoHomVal {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (m n : T.signature.SortType → ℕ)
    (A : NaturalModel S T m) (B : NaturalModel S T n)
    (α : (⟨m,A⟩ : NaturalModels S T) ≅ ⟨n,B⟩) :
    NaturalLinearStateFamily S id m n :=
  α.hom.val

/-- Changing the endpoint identifications only transports the preservation proof.
The forward state family can be read before specializing to a chart point. -/
private theorem modelIsoHomVal_reindex {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m n : T.signature.SortType → ℕ}
    {A A' : NaturalModel S T m} {B B' : NaturalModel S T n}
    (sourceSame : A = A') (targetSame : B = B')
    (α : (⟨m,A⟩ : NaturalModels S T) ≅ ⟨n,B⟩) :
    modelIsoHomVal m n A' B' (modelIsoReindex A A' B B' sourceSame targetSame α) =
      modelIsoHomVal m n A B α := rfl

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (n : (P.signature v).SortType → ℕ) (B : NaturalModel R (P.theory v) n)

/-- The original endpoint theory uses its original absence of relation symbols. -/
local instance readoutRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v

/-- The original endpoint theory uses its original absence of partial symbols. -/
local instance readoutPartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- All native isomorphisms use the existing owning category dictionary. -/
local instance readoutNaturalCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

/-- Read the map from a semantic vertex to the scalar extension of the fixed model to compare with
chart recovery in Corollary 8.9. -/
private abbrev semanticEndpointHomVal (D : SemanticDiagram P S) :
    SemanticEndpointIso P v n B D → NaturalLinearStateFamily S id (P.rank v) n :=
  modelIsoHomVal (S := S) (T := P.theory v) (P.rank v) n
    (D.models v) (B.baseChange (algebraMap R S))

/-- Use the coefficient point's algebra structure to read the chart's forward family before
reindexing the models in Corollary 8.9. -/
private abbrev nativeEndpointHomVal (f : BaseRing (R := R) P →ₐ[R] S) :
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    NativeEndpointIso P v n B (S := S) → NaturalLinearStateFamily S id (P.rank v) n := by
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  exact modelIsoHomVal (S := S) (T := P.theory v) (P.rank v) n
    (pointSourceModel (R := R) (S := S) P v) (pointTargetModel (S := S) P v n B)

/-- Original coefficient specialization preserves the complete forward state family. -/
theorem relativePointEquiv_hom_val (f : BaseRing (R := R) P →ₐ[R] S)
    (x : RelativePoint P v n B f) :
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    semanticEndpointHomVal P v n B (semanticPointEquiv (R := R) P f)
        (relativePointEquiv P v n B f x) =
      nativeEndpointHomVal P v n B f (pointIso P v n B x) := by
  letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
  exact modelIsoHomVal_reindex (T := P.theory v)
    (relativeSourceSame P v f) (relativeTargetSame P v n B f) (pointIso P v n B x)

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
