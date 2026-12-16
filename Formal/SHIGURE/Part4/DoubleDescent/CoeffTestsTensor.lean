import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveTensor
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEquations

/-! # Geometric tests for the tensor coefficient family of Theorem 10.6

## Implementation notes

At each declaration index the equations supply the proof needed to read
the given transition as pairwise data. Checking the domain maps on that
datum lets the inclusion Laws refer to those very domains. A separate
choice of pairwise data could change the local identifications. We keep
the comparison in the raw transition category so that every compatible
family of arrows can be recovered with its prescribed identifications.
-/

noncomputable section
namespace SHIGURE.DomainLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
open CoeffPairs.Nerve Transition.Family
universe w u v a
variable {k : Type u} [CommRing k] {I : Type w} {σ : I → Signature.{u}} {J : I → Type a}
  (P : ∀ i, AffineLawPresentation k (expanded (σ i))) (L : ∀ i, J i → Clause (σ i))
  {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (U : FppfCover.{u,v} X)

local notation "tensorSrc" => (fun i : I => source (TensorCover.models (expanded (σ i))) U.f)
local notation "tensorTgt" => (fun i : I => target (TensorCover.models (expanded (σ i))) U.f)

/-- At every index of Definition 10.4, test the geometric edges, the actual
domains and the written and inclusion Laws on the same tensor transition. -/
def coefficientTests : ObjectProperty (Transition.Family.Raw tensorSrc tensorTgt) :=
  Transition.Family.valid tensorSrc tensorTgt fun i D =>
    ∃ h : (equations (TensorCover.models (expanded (σ i))) U.f).valid D,
      both (DomainCover.localValid (σ i) U) (localLaws (P i) (L i) b U)
        (pairs ⟨D, (equations_iff (TensorCover.models (expanded (σ i))) U.f D).mp h⟩)

/-- The tests on the remaining coefficient direction in Theorem 10.6
detect exactly the conditions of the original tensor comparison. -/
theorem coefficientTests_iff (A : Transition.Family.Raw tensorSrc tensorTgt) :
    coefficientTests P L b U A ↔
      Transition.Family.valid tensorSrc tensorTgt (fun i => nerve (P i) (L i) b U) A := by
  constructor
  · intro h i
    obtain ⟨e, d⟩ := h i
    exact ⟨(equations_iff (TensorCover.models (expanded (σ i))) U.f _).mp e, d⟩
  · intro h i
    obtain ⟨e, d⟩ := h i
    exact ⟨(equations_iff (TensorCover.models (expanded (σ i))) U.f _).mpr e, d⟩

/-- Restriction of any family of tensor models in Theorem 10.3 passes
the geometric tests at all declaration indices of Theorem 10.6. -/
theorem coefficientFamily_tests (M : ∀ i, (laws (P i) (L i) b).FullSubcategory) :
    coefficientTests P L b U ((coefficientFamily P L b U).obj M).obj :=
  (coefficientTests_iff P L b U _).mpr ((coefficientFamily P L b U).obj M).property

/-- Theorem 10.6 on the coefficient axis. The tests characterize the
essential image inside the entire category of simultaneous transitions. -/
theorem coefficientTests_iff_image (A : Transition.Family.Raw tensorSrc tensorTgt) :
    coefficientTests P L b U A ↔
      ∃ M, Nonempty (((coefficientFamily P L b U).obj M).obj ≅ A) := by
  let R := coefficientFamily P L b U
  letI : R.IsEquivalence := coefficientFamily_equiv P L b U
  let Q := Transition.Family.valid tensorSrc tensorTgt (fun i => nerve (P i) (L i) b U)
  rw [coefficientTests_iff]
  constructor
  · intro h
    let D : Q.FullSubcategory := ⟨A, h⟩
    exact ⟨R.objPreimage D, ⟨Q.ι.mapIso (R.objObjPreimageIso D)⟩⟩
  · rintro ⟨M, ⟨e⟩⟩ i
    exact nerve_of_iso (P i) (L i) b U ((atIndex tensorSrc tensorTgt i).mapIso e)
      ((R.obj M).property i)

/-- Every arrow between the prescribed local data in Theorem 10.6
has a unique lift respecting any two chosen tensor identifications. -/
theorem coefficientFamily_existsUnique
    {A B : Transition.Family.Raw tensorSrc tensorTgt}
    {M N : ∀ i, (laws (P i) (L i) b).FullSubcategory}
    (e : ((coefficientFamily P L b U).obj M).obj ≅ A)
    (d : ((coefficientFamily P L b U).obj N).obj ≅ B) (f : A ⟶ B) :
    ∃! g : M ⟶ N, ((coefficientFamily P L b U).map g).hom ≫ d.hom = e.hom ≫ f := by
  let R := coefficientFamily P L b U
  letI : R.IsEquivalence := coefficientFamily_equiv P L b U
  let m : R.obj M ⟶ R.obj N := ObjectProperty.homMk (e.hom ≫ f ≫ d.inv)
  have h : (R.map (R.preimage m)).hom ≫ d.hom = e.hom ≫ f := by
    rw [R.map_preimage]
    change (e.hom ≫ f ≫ d.inv) ≫ d.hom = _
    rw [Category.assoc, Category.assoc, d.inv_hom_id, Category.comp_id]
  exact ⟨R.preimage m, h, fun _ hg =>
    R.map_injective (ObjectProperty.hom_ext _ ((cancel_mono d.hom).mp (hg.trans h.symm)))⟩

end SHIGURE.DomainLaws
