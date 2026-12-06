import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeDescent
import Formal.SHIGURE.Part2.Schemes.CanonicalDescentComparison

/-! # Actual prescribed-rank carriers recovered from polynomial descent data

Each original sort is descended by the existing prescribed-rank comparison
equivalence. Its counit recovers the original local modules and commutes with
every original transition. The overlap formula is expressed using native
module pullback and its composition comparisons.

## Implementation notes

The inputs are ordinary module descent data and local rank proofs. Effectivity
is supplied by the existing equivalence. A literal quasi-coherent presentation
keeps the chosen inverse opaque when reading the module comparisons.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent

variable {X : Scheme.{u}} {S : Type u}
  (cover : FppfCover.{u,v} X) (rank : S → ℕ)
  (D : S → FppfModuleDescentData cover)
  (localRanks : ∀ s i, IsFiniteLocallyFreeOfRank ((D s).obj i).obj (rank s))

/-- The existing prescribed-rank inverse applied to the datum at one original sort. -/
private def polynomialCarrierRankInverse (s : S) :
    (constantRankProperty (X := X) (rank s)).FullSubcategory :=
  (constantRankComparisonEquivalence cover (rank s)).inverse.obj ⟨D s, localRanks s⟩

/-- The actual module sheaf descended at the specified original sort. -/
def descendedPolynomialCarrier (s : S) : X.Modules :=
  (polynomialCarrierRankInverse cover rank D localRanks s).obj.obj

/-- The prescribed-rank inverse supplies the quasi-coherence of the actual carrier. -/
theorem descendedPolynomialCarrier_quasiCoherent (s : S) :
    IsQuasiCoherentModule (descendedPolynomialCarrier cover rank D localRanks s) :=
  (polynomialCarrierRankInverse cover rank D localRanks s).obj.property

/-- The recovered carrier has the original specified rank, including rank zero. -/
theorem descendedPolynomialCarrier_rank (s : S) :
    IsFiniteLocallyFreeOfRank (descendedPolynomialCarrier cover rank D localRanks s) (rank s) :=
  (polynomialCarrierRankInverse cover rank D localRanks s).property

/-- The literal quasi-coherent carrier and the original chosen inverse have identical modules. -/
private def polynomialCarrierToInverseIso (s : S) :
    (⟨descendedPolynomialCarrier cover rank D localRanks s,
      descendedPolynomialCarrier_quasiCoherent cover rank D localRanks s⟩ :
        quasiCoherentModulesPseudofunctor.obj (.mk (op X))) ≅
      (polynomialCarrierRankInverse cover rank D localRanks s).obj :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- Forgetting the rank predicate reads the existing counit as an isomorphism of whole descent data. -/
private def polynomialCarrierInverseComparisonIso (s : S) :
    (fppfModuleComparison cover).obj
        (polynomialCarrierRankInverse cover rank D localRanks s).obj ≅ D s :=
  (ObjectProperty.ι (constantRankDescentProperty cover (rank s))).mapIso
    ((constantRankComparisonEquivalence cover (rank s)).counitIso.app ⟨D s, localRanks s⟩)

/-- The comparison counit recovers the original entire carrier datum at each sort. -/
def descendedPolynomialCarrierComparisonIso (s : S) :
    (fppfModuleComparison cover).obj
      ⟨descendedPolynomialCarrier cover rank D localRanks s,
        descendedPolynomialCarrier_quasiCoherent cover rank D localRanks s⟩ ≅ D s :=
  (fppfModuleComparison cover).mapIso
      (polynomialCarrierToInverseIso cover rank D localRanks s) ≪≫
    polynomialCarrierInverseComparisonIso cover rank D localRanks s

/-- The native pulled-back global carrier identifies with each original local module. -/
def descendedPolynomialCarrierIso (i : cover.I₀) (s : S) :
    (Scheme.Modules.pullback (cover.f i)).obj
        (descendedPolynomialCarrier cover rank D localRanks s) ≅ ((D s).obj i).obj :=
  (ObjectProperty.ι _).mapIso ((fppfModuleDescentEvaluation cover i).mapIso
    (descendedPolynomialCarrierComparisonIso cover rank D localRanks s))

/-- The native local carrier isomorphism is the original component of the whole counit. -/
theorem descendedPolynomialCarrierIso_hom (i : cover.I₀) (s : S) :
    (descendedPolynomialCarrierIso cover rank D localRanks i s).hom =
      (((descendedPolynomialCarrierComparisonIso cover rank D localRanks s).hom).hom i).hom :=
  rfl

/-- Forgetting quasi-coherence reads pullback of a map as the actual module pullback map. -/
private theorem polynomialCarrierPullbackMap_hom {A B : Scheme.{u}} (f : B ⟶ A)
    {M N : quasiCoherentModulesPseudofunctor.obj (.mk (op A))} (m : M ⟶ N) :
    ((quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.map m).hom =
      (Scheme.Modules.pullback f).map m.hom :=
  rfl

/-- An ordinary descent morphism commutes with transitions as native module-sheaf maps. -/
private theorem polynomialCarrierDescentMap_comm {Y : Scheme.{u}}
    {A B : FppfModuleDescentData cover} (m : A ⟶ B)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map (m.hom i).hom ≫ (B.hom q p r hp hr).hom =
      (A.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (m.hom j).hom := by
  have h := congrArg (fun k => k.hom) (m.comm q p r hp hr)
  dsimp only [] at h
  rw [@ObjectProperty.FullSubcategory.comp_hom Y.Modules _ (fun M => IsQuasiCoherentModule M),
    @ObjectProperty.FullSubcategory.comp_hom Y.Modules _ (fun M => IsQuasiCoherentModule M),
    polynomialCarrierPullbackMap_hom p, polynomialCarrierPullbackMap_hom r] at h
  exact h

/-- The recovered local modules respect every original transition through native comparisons. -/
theorem descendedPolynomialCarrierIso_comm {Y : Scheme.{u}}
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (s : S) :
    (Scheme.Modules.pullback p).map
        (descendedPolynomialCarrierIso cover rank D localRanks i s).hom ≫
        ((D s).hom q p r hp hr).hom =
      (((Scheme.Modules.pullbackComp p (cover.f i)).hom.app
          (descendedPolynomialCarrier cover rank D localRanks s) ≫
        (Scheme.Modules.pullbackCongr hp).hom.app
          (descendedPolynomialCarrier cover rank D localRanks s)) ≫
       ((Scheme.Modules.pullbackCongr hr.symm).hom.app
          (descendedPolynomialCarrier cover rank D localRanks s) ≫
        (Scheme.Modules.pullbackComp r (cover.f j)).inv.app
          (descendedPolynomialCarrier cover rank D localRanks s))) ≫
      (Scheme.Modules.pullback r).map
        (descendedPolynomialCarrierIso cover rank D localRanks j s).hom := by
  have h := polynomialCarrierDescentMap_comm cover
    (descendedPolynomialCarrierComparisonIso cover rank D localRanks s).hom q p r hp hr
  rw [canonicalComparison_forget cover.X cover.f
    ⟨descendedPolynomialCarrier cover rank D localRanks s,
      descendedPolynomialCarrier_quasiCoherent cover rank D localRanks s⟩ q p r hp hr] at h
  simpa only [descendedPolynomialCarrierIso_hom] using h

end SHIGURE.PolynomialRealizations
