import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeFront

/-! # The comparison to the original complex at each horizontal degree (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i : ℕ)

/-- Every original form lifts if the evaluations are onto. -/
theorem front_surjective (X : SimplicialObject (Tower A))
    (hs : ∀ j : ℕ, Function.Surjective (Third.augmentation (X.obj (op ⦋j⦌))).hom)
    (n : ℕ) : Function.Surjective ((toOriginal X).f n) :=
  augment_surjective (K := (double A).obj X) (C := (original A).obj X)
    (front X) (front_h X) (front_v X) hs n

/-- The new resolution can be removed whenever the complexes of forms
are exact with the prescribed augmentations. -/
theorem front_quasiIso (X : SimplicialObject (Tower A))
    (hs : ∀ j : ℕ, Function.Surjective (Third.augmentation (X.obj (op ⦋j⦌))).hom)
    (hz : ∀ j : ℕ, Function.Exact (((Third.chain A).obj (X.obj (op ⦋j⦌))).d 1 0).hom
      (Third.augmentation (X.obj (op ⦋j⦌))).hom)
    (hp : ∀ j n : ℕ, Function.Exact (((Third.chain A).obj (X.obj (op ⦋j⦌))).d (n+2) (n+1)).hom
      (((Third.chain A).obj (X.obj (op ⦋j⦌))).d (n+1) n).hom) :
    QuasiIso (toOriginal X) :=
  quasiIso_augment (K := (double A).obj X) (C := (original A).obj X)
    (front X) (front_h X) hs hz hp

/-- Resolve the two indexing conventions before evaluating the forms. -/
theorem vertex (j : ℕ) : (Relabel.vertical f i).obj (op ⦋j⦌) = pair f (i+1) (j+1) := rfl

/-- Every original form lifts to the inner total. -/
theorem return_surjective (n : ℕ) :
    Function.Surjective ((toOriginal (Relabel.vertical f i)).f n) :=
  front_surjective _ (fun j => by rw [vertex]; exact Third.pair_onto f i j) n

/-- The inner total computes the original alternating complex of absolute forms. -/
theorem return_quasiIso : QuasiIso (toOriginal (Relabel.vertical f i)) :=
  front_quasiIso _ (fun j => by rw [vertex]; exact Third.pair_onto f i j)
    (fun j => by rw [vertex]; exact Third.pair_zero f i j)
    (fun j => by rw [vertex]; exact Third.pair_succ f i j)

end SHIGURE.Transitivity.Bridge
