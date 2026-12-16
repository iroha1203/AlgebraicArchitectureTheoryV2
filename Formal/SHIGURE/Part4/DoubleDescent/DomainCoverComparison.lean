import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverIso

/-! # Pairwise descent for tensor relations and partial operations -/

noncomputable section
namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u v
variable {X : Scheme.{u}} {sig : Signature.{u}} (U : FppfCover.{u,v} X)

/-- Test validity on the members of the actual cover. The transition
isomorphisms are on the double fiber products of Definition 10.2. -/
def localValid (sig : Signature.{u}) (U : FppfCover.{u,v} X) :
    ObjectProperty (CoeffPairs.Data (TensorCover.models (expanded sig)) U.f) :=
  fun D => ∀ i, valid sig (U.X i) (D.obj i)

/-- Descent data with genuine relations and specified domains. -/
abbrev Data (sig : Signature.{u}) (U : FppfCover.{u,v} X) :=
  (localValid sig U).FullSubcategory

/-- Isomorphisms on the original pieces transport all the domain tests. -/
theorem localValid_of_iso {D E : CoeffPairs.Data (TensorCover.models (expanded sig)) U.f}
    (e : D ≅ E) (h : localValid sig U D) : localValid sig U E := by
  intro i
  exact valid_of_iso ((descentEvaluation (TensorCover.models (expanded sig)) U.f i).mapIso
    ((CoeffPairs.extend _ _).mapIso e)) (h i)

/-- The restriction functor to the pairwise data. -/
def comparison (sig : Signature.{u}) (U : FppfCover.{u,v} X) :
    TensorDomains.Model X sig ⥤ Data sig U :=
  TensorLaws.restrict (CoeffPairs.comparison (TensorCover.models (expanded sig)) U.f)
    (valid sig X) (localValid sig U) (valid_iff_cover U)

/-- Theorem 10.3 with relations, partial operations and all maps. -/
theorem isEquivalence (sig : Signature.{u}) (U : FppfCover.{u,v} X) :
    (comparison sig U).IsEquivalence := by
  letI := TensorCover.pairwise (expanded sig) U
  exact TensorLaws.restrict_isEquivalence
    (CoeffPairs.comparison (TensorCover.models (expanded sig)) U.f)
    (valid sig X) (localValid sig U) (valid_iff_cover U) (localValid_of_iso U)

/-- The original Zariski restriction gives the same equivalence. -/
theorem zariski (sig : Signature.{u}) (opens : Scheme.OpenCover.{v} X) :
    (comparison sig (effectiveOpenCoverAsFppf opens)).IsEquivalence :=
  isEquivalence sig _

/-- The global presentation actually obtained by tensor descent. -/
def assembled (D : CoeffPairs.Data (TensorCover.models (expanded sig)) U.f) :
    Presentation X sig :=
  TensorCover.global U ((CoeffPairs.extend _ _).obj D)

/-- The original local isomorphisms exhibit this presentation as effective. -/
def assemblyIso (D : CoeffPairs.Data (TensorCover.models (expanded sig)) U.f) :
    (CoeffPairs.comparison (TensorCover.models (expanded sig)) U.f).obj (assembled U D) ≅ D :=
  (CoeffPairs.evaluate _ _).mapIso (TensorCover.effective U ((CoeffPairs.extend _ _).obj D))
    ≪≫ CoeffPairs.restore D

/-- Validity of the assembled structure is precisely validity on each piece. -/
theorem assembled_iff (D : CoeffPairs.Data (TensorCover.models (expanded sig)) U.f) :
    valid sig X (assembled U D) ↔ localValid sig U D := by
  let e := assemblyIso U D
  exact (valid_iff_cover U _).trans
    ⟨localValid_of_iso U e, localValid_of_iso U e.symm⟩

/-- The recovered tensor model, with its actual domains. -/
def global (D : Data sig U) : TensorDomains.Model X sig :=
  ⟨assembled U D.obj, (assembled_iff U _).mpr D.property⟩

/-- The isomorphism preserves the specified domain and operation symbols. -/
def effective (D : Data sig U) : (comparison sig U).obj (global U D) ≅ D :=
  ObjectProperty.isoMk _ (assemblyIso U D.obj)

end SHIGURE.DomainCover
