import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsIso
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsPull

/-! # Tensor equations together with arbitrary families of inclusion Laws -/

noncomputable section
namespace SHIGURE.DomainLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u v w
variable {k : Type u} [CommRing k] {sig : Signature.{u}} {I : Type w}
    (P : AffineLawPresentation k (expanded sig)) (L : I → Clause sig)
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (U : FppfCover.{u,v} X)

/-- Written equations can use the domain operations of the expanded
signature. Each inclusion uses only the indicated subobjects. -/
def laws : ObjectProperty (TensorDomains.Model X sig) :=
  fun A => TensorLaws.laws P b A.obj ∧ ∀ j, Holds A (L j)

/-- Check the two kinds of Law with the actual local coefficients. -/
def localLaws : ObjectProperty (DomainCover.Data sig U) :=
  fun D => ∀ i, laws P L (U.f i ≫ b) (DomainCover.piece U D i)

/-- Theorem 10.3 detects all these Laws at once on the original cover. -/
theorem laws_iff (A : TensorDomains.Model X sig) :
    laws P L b A ↔ localLaws P L b U ((DomainCover.comparison sig U).obj A) := by
  constructor
  · intro h i
    exact ⟨(TensorLaws.laws_iff P b U A.obj).mp h.1 i,
      fun j => (holds_iff_cover U A (L j)).mp (h.2 j) i⟩
  · intro h
    exact ⟨(TensorLaws.laws_iff P b U A.obj).mpr (fun i => (h i).1),
      fun j => (holds_iff_cover U A (L j)).mpr (fun i => (h i).2 j)⟩

/-- Original models related by a structure isomorphism satisfy the
same equations and inclusions. -/
theorem laws_of_iso {A B : TensorDomains.Model X sig}
    (e : A ≅ B) (h : laws P L b A) : laws P L b B := by
  let t := (valid sig X).ι.mapIso e
  let t' := (ObjectProperty.ι (fun A : SchemeTensorStructure X (expanded sig) =>
    ∀ s, IsQuasiCoherentModule (A.carrier s))).mapIso t
  exact ⟨(SatisfiesSchemeLaws.iff_of_iso P b t').mp h.1,
    fun j => holds_of_iso e (L j) (h.2 j)⟩

/-- Transport along the pairwise descent isomorphism uses its original
component isomorphisms, retaining the given domains. -/
theorem localLaws_of_iso {D E : DomainCover.Data sig U} (e : D ≅ E)
    (h : localLaws P L b U D) : localLaws P L b U E :=
  fun i => laws_of_iso P L _ ((DomainCover.evaluate U i).mapIso e) (h i)

/-- Read off the Laws on the global object obtained by effective descent. -/
theorem global_iff (D : DomainCover.Data sig U) :
    laws P L b (DomainCover.global U D) ↔ localLaws P L b U D := by
  let e := DomainCover.effective U D
  exact (laws_iff P L b U _).trans
    ⟨localLaws_of_iso P L b U e, localLaws_of_iso P L b U e.symm⟩

/-- Restrict while retaining every map preserving the primitive structure. -/
def comparison : (laws P L b).FullSubcategory ⥤ (localLaws P L b U).FullSubcategory :=
  TensorLaws.restrict (DomainCover.comparison sig U) _ _ (laws_iff P L b U)

/-- The comparison in Theorem 10.3 is an equivalence for every fppf family. -/
theorem isEquivalence : (comparison P L b U).IsEquivalence := by
  letI := DomainCover.isEquivalence sig U
  exact TensorLaws.restrict_isEquivalence (DomainCover.comparison sig U)
    _ _ (laws_iff P L b U) (localLaws_of_iso P L b U)

/-- The open-cover comparison on the given open immersions. -/
theorem zariski (V : Scheme.OpenCover.{v} X) :
    (comparison P L b (effectiveOpenCoverAsFppf V)).IsEquivalence :=
  isEquivalence P L b _

/-- Every Hom is retained with its original pullback on the members. -/
theorem comparison_map {A B : (laws P L b).FullSubcategory} (m : A ⟶ B) (i : U.I₀) :
    letI : Flat (U.f i) := (U.map_prop i).1
    (DomainCover.evaluate U i).map ((comparison P L b U).map m).hom =
      (DomainCover.pull sig (U.f i)).map m.hom := rfl

end SHIGURE.DomainLaws
