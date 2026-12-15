import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionTor
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionMap

/-!
# Naturality of the comparison in C.10

Implementation notes. The map on increments is induced by the base change
of the original module map. Its action on common residues can be checked on
pure tensors before passing to the quotient. Naturality of the connecting
map then identifies it with the induced map on Tor cokernels.
-/

noncomputable section
namespace SHIGURE.Intersection

open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u
variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Type u) [CommRing S] [Algebra R S]
  (U V : Submodule R M) (U' V' : Submodule R N) (f : M →ₗ[R] N)

section General
variable {A E F : Type u} [CommRing A] [AddCommGroup E] [Module A E]
  [AddCommGroup F] [Module A F]

/-- The induced map on subquotients when both submodules are preserved. -/
def portionMap (J I : Submodule A E) (J' I' : Submodule A F) (g : E →ₗ[A] F)
    (hJ : J ≤ J'.comap g) (hI : I ≤ I'.comap g) : portion J I →ₗ[A] portion J' I' :=
  (I.comap J.subtype).mapQ (I'.comap J'.subtype) (g.restrict hJ)
    (fun _ hx => hI hx)

/-- Choose a numerator representative of a quotient element. -/
theorem portion_rep (J I : Submodule A E) (y : portion J I) :
    ∃ x : J, Submodule.Quotient.mk x = y :=
  (I.comap J.subtype).mkQ_surjective y

end General

/-- A map carrying a submodule into another also carries the tensor images
into each other, with no injectivity requirement. -/
theorem baseChange_preserves (hu : U ≤ U'.comap f) :
    U.baseChange S ≤ (U'.baseChange S).comap (f.baseChange S) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(f.restrict hu).baseChange S x, ?_⟩
  change U'.subtype.baseChange S ((f.restrict hu).baseChange S x) =
    f.baseChange S (U.subtype.baseChange S x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s u => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable (hu : U ≤ U'.comap f) (hv : V ≤ V'.comap f)

/-- Induced map on the intersection of the tensor images. -/
def numeratorMap : numerator S U V →ₗ[S] numerator S U' V' :=
  (f.baseChange S).restrict (inf_le_inf (baseChange_preserves S U U' f hu)
    (baseChange_preserves S V V' f hv))

/-- The quotient map on the increments of C.10. -/
def gainMap : Gain S U V →ₗ[S] Gain S U' V' :=
  portionMap (numerator S U V) ((U ⊓ V : Submodule R M).baseChange S)
    (numerator S U' V') ((U' ⊓ V' : Submodule R N).baseChange S) (f.baseChange S)
    (inf_le_inf (baseChange_preserves S U U' f hu) (baseChange_preserves S V V' f hv))
    (baseChange_preserves S (U ⊓ V) (U' ⊓ V') f (inf_le_inf hu hv))

/-- The map on representatives is given by f after scalar extension. -/
theorem gainMap_mk (x : numerator S U V) :
    gainMap S U V U' V' f hu hv (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (numeratorMap S U V U' V' f hu hv x) := rfl

/-- Taking the common residue commutes with a map preserving the submodules. -/
theorem gainEquiv_natural (x : Gain S U V) :
    (gainEquiv S U' V' (gainMap S U V U' V' f hu hv x)).val =
      (pairMap U V U' V' f hu hv).τ₁.hom.baseChange S (gainEquiv S U V x).val := by
  obtain ⟨x, rfl⟩ := portion_rep (numerator S U V) ((U ⊓ V : Submodule R M).baseChange S) x
  change ((U' ⊓ V' : Submodule R N).mkQ.baseChange S) (f.baseChange S x.val) =
    (pairMap U V U' V' f hu hv).τ₁.hom.baseChange S
      (((U ⊓ V : Submodule R M).mkQ.baseChange S) x.val)
  generalize x.val = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Proposition C.10, the naturality square for any linear map taking
U into U' and V into V'. Both arrows are induced directly on quotients. -/
theorem intersectionTor_natural (x : Gain S U V) :
    intersectionTor S U' V' (gainMap S U V U' V' f hu hv x) =
      cokerMap (ModuleCat.of R S) (pairMap U V U' V' f hu hv) (intersectionTor S U V x) := by
  let e := cokerEquiv (ModuleCat.of R S) (pair_shortExact U V)
  let e' := cokerEquiv (ModuleCat.of R S) (pair_shortExact U' V')
  apply e'.injective
  apply Subtype.ext
  change (e' (e'.symm (gainEquiv S U' V' (gainMap S U V U' V' f hu hv x)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  refine (gainEquiv_natural S U V U' V' f hu hv x).trans ?_
  symm
  refine (cokerEquiv_natural (ModuleCat.of R S) (pairMap U V U' V' f hu hv)
    (pair_shortExact U V) (pair_shortExact U' V') _).trans ?_
  change (pairMap U V U' V' f hu hv).τ₁.hom.baseChange S
    (e (e.symm (gainEquiv S U V x))).val = _
  rw [LinearEquiv.apply_symm_apply]

end SHIGURE.Intersection
