import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecords

/-! # Assembly of tested records at prescribed names

## Implementation notes

Use the assembly already used for the object and arrow tests. Its
counit satisfies the comparison test because it assembles to the
inverse of the specified change of name. Only that comparison is
required to preserve admission.
-/

noncomputable section

universe u v w z

namespace SHIGURE.Reconstruction.Relative.Criteria

open CategoryTheory

variable {X : Type u} [Category.{v} X] [IsGroupoid X]
  {Y : Type w} [Category.{z} Y] [IsGroupoid Y] (t : Criteria X)
  (N : X ≌ Y) (h : t.Renaming N)

/-- The counit itself passes the comparison test. -/
theorem counit_allowed (y : (t.read N).Record) (r : t.Renaming N) :
    ((t.read N).arrows _ _).value (N.counit.app y.data) := by
  change (t.arrows _ _).value (N.inverse.map (N.counit.app y.data))
  rw [← N.unitInv_app_inverse]
  obtain ⟨hx, u⟩ := r _ y.admitted
  have e := t.symm y.admitted hx _ u
  rw [IsIso.inv_eq_of_hom_inv_id (N.unitIso.hom_inv_id_app _)] at e
  exact e

/-- Read each assembled object back at the specified counit. -/
def counit : t.assembly N ⋙ t.reading N h ≅ 𝟭 _ :=
  NatIso.ofComponents (fun y => asIso
    (⟨N.counit.app y.data, t.counit_allowed N y h⟩ :
      ((t.assembly N ⋙ t.reading N h).obj y) ⟶ y)) (by
      intro x y f
      exact Subtype.ext (N.counit.naturality f.val))

/-- The underlying equivalence acts on each leg by its specified functor. -/
def paired : t.Record ≌ (t.read N).Record where
  functor := t.reading N h
  inverse := t.assembly N
  unitIso := t.unit N h
  counitIso := t.counit N h
  functor_unitIso_comp x := Subtype.ext (N.functor_unitIso_comp x.data)

end SHIGURE.Reconstruction.Relative.Criteria
