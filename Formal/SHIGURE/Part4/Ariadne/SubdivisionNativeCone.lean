import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeData
import Mathlib.Algebra.Group.Prod

/-! # §11.8 — The direct sum of cochain complexes in Theorem 11.12

## Implementation notes

Taking the subdivided complex itself as the point of the bicone keeps
the contraction as its first projection. Choosing an abstract biproduct
first would require transporting the contraction through a comparison
isomorphism before applying the cohomology functor.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Split.Coordinates
open CategoryTheory CategoryTheory.Limits
universe a

variable {X Y Z : CochainComplex Ab.{a} ℕ} (c : Coordinates Z X Y)

/-- The first coordinate gives the contraction onto the old complex. -/
def fst : Z ⟶ X :=
  assemble (fun i => (AddMonoidHom.fst _ _).comp (c.read i).toAddMonoidHom)
    (fun i z => congrArg Prod.fst (c.step i z))

/-- The second coordinate records the extra vertex and edge corrections. -/
def snd : Z ⟶ Y :=
  assemble (fun i => (AddMonoidHom.snd _ _).comp (c.read i).toAddMonoidHom)
    (fun i z => congrArg Prod.snd (c.step i z))

/-- Extend an old cochain with zero extra coordinate and invert the change of variables. -/
def inl : X ⟶ Z :=
  assemble (fun i => (c.read i).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)) (by
    intro i x
    change (c.read (i+1)).symm (X.d i (i+1) x, 0) =
      Z.d i (i+1) ((c.read i).symm (x, 0))
    apply (c.read (i+1)).injective
    rw [AddEquiv.apply_symm_apply, c.step, AddEquiv.apply_symm_apply]
    exact Prod.ext rfl (map_zero (Y.d i (i+1)).hom).symm)

/-- An isolated correction has zero contraction in the old complex. -/
def inr : Y ⟶ Z :=
  assemble (fun i => (c.read i).symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)) (by
    intro i y
    change (c.read (i+1)).symm (0, Y.d i (i+1) y) =
      Z.d i (i+1) ((c.read i).symm (0, y))
    apply (c.read (i+1)).injective
    rw [AddEquiv.apply_symm_apply, c.step, AddEquiv.apply_symm_apply]
    exact Prod.ext (map_zero (X.d i (i+1)).hom).symm rfl)

/-- Check the bicone identities on elements of each cochain group. -/
private theorem cochain_ext {f g : X ⟶ Y}
    (h : ∀ i (x : X.X i), f.f i x = g.f i x) : f = g :=
  HomologicalComplex.hom_ext f g fun i => AddCommGrpCat.hom_ext (AddMonoidHom.ext (h i))

/-- The inverse coordinate changes give the four projection-inclusion identities. -/
def bicone : BinaryBicone X Y where
  pt := Z
  fst := c.fst
  snd := c.snd
  inl := c.inl
  inr := c.inr
  inl_fst := cochain_ext fun i x => congrArg Prod.fst ((c.read i).apply_symm_apply (x, 0))
  inl_snd := cochain_ext fun i x => congrArg Prod.snd ((c.read i).apply_symm_apply (x, 0))
  inr_fst := cochain_ext fun i y => congrArg Prod.fst ((c.read i).apply_symm_apply (0, y))
  inr_snd := cochain_ext fun i y => congrArg Prod.snd ((c.read i).apply_symm_apply (0, y))

/-- Reassembling the two coordinates recovers every subdivided cochain. -/
theorem total : c.bicone.fst ≫ c.bicone.inl + c.bicone.snd ≫ c.bicone.inr = 𝟙 Z := by
  apply cochain_ext
  intro i z
  change (c.read i).symm ((c.read i z).1, 0) + (c.read i).symm (0, (c.read i z).2) = z
  apply (c.read i).injective
  rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact Prod.ext (add_zero _) (zero_add _)

/-- Theorem 11.12 uses both universal properties of the cochain direct sum. -/
def bilimit : c.bicone.IsBilimit :=
  isBinaryBilimitOfTotal c.bicone c.total

end SHIGURE.Ariadne.Subdivision.Split.Coordinates
