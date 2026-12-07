import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRelativePoints

/-! # The complete state map in the original relative endpoint chart -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

private def modelIsoHomVal {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (m n : T.signature.SortType → ℕ)
    (A : NaturalModel S T m) (B : NaturalModel S T n)
    (α : (⟨m,A⟩ : NaturalModels S T) ≅ ⟨n,B⟩) :
    NaturalLinearStateFamily S id m n :=
  α.hom.val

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

private abbrev semanticEndpointHomVal (D : SemanticDiagram P S) :
    SemanticEndpointIso P v n B D → NaturalLinearStateFamily S id (P.rank v) n :=
  modelIsoHomVal (S := S) (T := P.theory v) (P.rank v) n
    (D.models v) (B.baseChange (algebraMap R S))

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
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
