import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsModels

/-!
# Descent for tensor structures satisfying written Laws (Theorem 10.3)

The chart isomorphisms of the quasi-coherent tensor construction identify
the Laws on its output with those on the given pairwise datum. Restricting
the comparison to these full subcategories retains every compatible map.
-/

noncomputable section
namespace SHIGURE.TensorLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u v
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))
  (U : FppfCover.{u,v} X)

/-- Transport the local Laws of Setting 10.1 by evaluating an isomorphism
of pairwise data on each chart and applying the Law invariance of Part II. -/
theorem localLaws_of_iso {D E : CoeffPairs.Data (TensorCover.models sig) U.f}
    (e : D ≅ E) (h : localLaws P b U D) : localLaws P b U E := by
  intro i
  let ei : D.obj i ≅ E.obj i :=
    (descentEvaluation (TensorCover.models sig) U.f i).mapIso
      ((CoeffPairs.extend _ _).mapIso e)
  exact (SatisfiesSchemeLaws.iff_of_iso P (U.f i ≫ b)
    ((ObjectProperty.ι (fun A : SchemeTensorStructure (U.X i) sig =>
      ∀ s, IsQuasiCoherentModule (A.carrier s))).mapIso ei)).mp (h i)

/-- Theorem 10.3 on the actual object glued from the pairwise datum of
Definition 10.2. The comparison isomorphism supplies transport both ways. -/
theorem global_iff (D : CoeffPairs.Data (TensorCover.models sig) U.f) :
    laws P b (TensorCover.global U ((CoeffPairs.extend _ _).obj D)) ↔
      localLaws P b U D := by
  let e := (CoeffPairs.evaluate (TensorCover.models sig) U.f).mapIso
    (TensorCover.effective U ((CoeffPairs.extend _ _).obj D)) ≪≫ CoeffPairs.restore D
  exact (laws_iff P b U _).trans
    ⟨localLaws_of_iso P b U e, localLaws_of_iso P b U e.symm⟩

/-- Theorem 10.3 for the total tensor operations and Laws of Setting 10.1
over any fppf cover, using effective descent of the primitive structures. -/
theorem comparison_isEquivalence : (comparison P b U).IsEquivalence := by
  letI := TensorCover.pairwise sig U
  exact restrict_isEquivalence (CoeffPairs.comparison (TensorCover.models sig) U.f)
    (laws P b) (localLaws P b U) (laws_iff P b U) (localLaws_of_iso P b U)

/-- The comparison in Theorem 10.3 pulls back the original structure map
on each member of the cover, including when the map is noninvertible. -/
theorem comparison_map {A B : (laws P b).FullSubcategory} (h : A ⟶ B) (i : U.I₀) :
    ((comparison P b U).map h).hom.hom.hom i =
      (schemeStructurePullbackFunctor (U.f i)).map h.hom := rfl

variable (opens : Scheme.OpenCover.{v} X)

/-- Zariski case of Theorem 10.3, using the flatness and local finite
presentation of the given open immersions. -/
theorem zariski_isEquivalence :
    (comparison P b (effectiveOpenCoverAsFppf opens)).IsEquivalence :=
  comparison_isEquivalence P b (effectiveOpenCoverAsFppf opens)

/-- The Zariski comparison of Theorem 10.3 uses the original open
restrictions on all morphisms of structures satisfying the Laws. -/
theorem zariski_map {A B : (laws P b).FullSubcategory} (h : A ⟶ B) (i : opens.I₀) :
    ((comparison P b (effectiveOpenCoverAsFppf opens)).map h).hom.hom.hom i =
      (schemeStructurePullbackFunctor (opens.f i)).map h.hom :=
  comparison_map P b (effectiveOpenCoverAsFppf opens) h i

end SHIGURE.TensorLaws
