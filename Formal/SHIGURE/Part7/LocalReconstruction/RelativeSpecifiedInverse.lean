import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFibers

/-! # Specifying each restored object before assembling comparisons

## Implementation notes

In a two-fiber product the object includes the identification on the
overlap. To transport that identification in a family one needs the
actual reconstruction of each local table. Given the specified objects
and their identifications, lift each comparison between those endpoints
using full faithfulness. Both the unit and counit are now prescribed.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.Specified

open CategoryTheory

variable {X Y : Type*} [Category* X] [Category* Y]
  {F : X ⥤ Y} (p : F.FullyFaithful) (A : Y → X) (e : ∀ y, F.obj (A y) ≅ y)

/-- Recover each local comparison at its own assembled endpoints. -/
def assembly : Y ⥤ X where
  obj := A
  map {x y} f := p.preimage ((e x).hom ≫ f ≫ (e y).inv)
  map_id x := by
    apply p.map_injective
    rw [p.map_preimage, Category.id_comp, Iso.hom_inv_id, F.map_id]
  map_comp {x y z} f g := by
    apply p.map_injective
    simp only [F.map_comp, p.map_preimage, Category.assoc, Iso.inv_hom_id_assoc]

/-- Every lifted arrow reads back to its graph with the given endpoint labels. -/
theorem assembly_map {x y : Y} (f : x ⟶ y) :
    F.map ((assembly p A e).map f) = (e x).hom ≫ f ≫ (e y).inv := p.map_preimage _

/-- The supplied restoration acts naturally on all comparisons. -/
def counit : assembly p A e ⋙ F ≅ 𝟭 _ :=
  NatIso.ofComponents e (by
    intro x y f
    change F.map ((assembly p A e).map f) ≫ (e y).hom = (e x).hom ≫ f
    rw [assembly_map, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Recover the unique unit that reads to the inverse restoration. -/
def unit : 𝟭 X ≅ F ⋙ assembly p A e :=
  NatIso.ofComponents (fun x => p.preimageIso (e (F.obj x)).symm) (by
    intro x y f
    apply p.map_injective
    change F.map (f ≫ p.preimage (e (F.obj y)).inv) =
      F.map (p.preimage (e (F.obj x)).inv ≫ (assembly p A e).map (F.map f))
    rw [F.map_comp, F.map_comp, assembly_map, p.map_preimage, p.map_preimage, Iso.inv_hom_id_assoc])

/-- Use the fixed assembly functor and the stipulated unit and counit. -/
def equivalence : X ≌ Y where
  functor := F
  inverse := assembly p A e
  unitIso := unit p A e
  counitIso := counit p A e
  functor_unitIso_comp x := by
    change F.map (p.preimage (e (F.obj x)).inv) ≫ (e (F.obj x)).hom = _
    rw [p.map_preimage, Iso.inv_hom_id]

end SHIGURE.Reconstruction.Relative.Specified
