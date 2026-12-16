import Formal.SHIGURE.Part4.DoubleDescent.InclusionRead

/-!
# Local inverses in the descent category (Theorem 10.3)

## Implementation notes

The overlap equation of Definition 10.2 suffices to construct an inverse
from the given local inverses. Keeping their components explicit lets
later gluing constructions use the chosen identifications on each patch.
-/

noncomputable section
namespace SHIGURE.Inclusion.Data
open CategoryTheory
universe u v w t
variable {C : Type u} [Preorder C] {F : Cᵒᵖ ⥤ Cat.{v,w}} {I : Type t} {U : I → C}
  {A B : Data F U}

/-- Construct an isomorphism of descent data from compatible local
isomorphisms. The inverse square follows by cancelling the restricted
forward maps in the square of Definition 10.2. -/
def isoMk (e : ∀ i, A.obj i ≅ B.obj i)
    (comm : ∀ (i j : I) {V : C} (hi : V ≤ U i) (hj : V ≤ U j),
      (A.iso i j hi hj).hom ≫ (res F hi).map (e i).hom =
        (res F hj).map (e j).hom ≫ (B.iso i j hi hj).hom) : A ≅ B where
  hom := ⟨fun i => (e i).hom, comm⟩
  inv := {
    app := fun i => (e i).inv
    comm := by
      intro i j V hi hj
      apply (cancel_epi ((res F hj).map (e j).hom)).mp
      apply (cancel_mono ((res F hi).map (e i).hom)).mp
      simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id,
        Iso.map_hom_inv_id_assoc]
      exact (comm i j hi hj).symm }
  hom_inv_id := Data.ext fun i => (e i).hom_inv_id
  inv_hom_id := Data.ext fun i => (e i).inv_hom_id

/-- The local inverse step of Theorem 10.3. The projections jointly
reflect invertibility for every family of patches, including the empty family. -/
theorem isIso_iff_isIso_app (f : A ⟶ B) : IsIso f ↔ ∀ i, IsIso (f.app i) := by
  constructor
  · intro hf i
    exact (project (F := F) (U := U) i).map_isIso f
  · intro h
    exact (isoMk (A := A) (B := B) (fun i => asIso (f.app i)) f.comm).isIso_hom

end SHIGURE.Inclusion.Data
