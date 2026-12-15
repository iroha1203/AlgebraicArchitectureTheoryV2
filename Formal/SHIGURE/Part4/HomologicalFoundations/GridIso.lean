import Formal.SHIGURE.Part4.HomologicalFoundations.GridComparisonD

/-! # Chain isomorphism with the standard total complex (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] (K : Grid R)
local notation "c" => ComplexShape.down ℕ
local notation "std" => HomologicalComplex₂.total K c

/-- The coproduct comparison intertwines the two signed differentials. -/
theorem compare_d (n : ℕ) :
    K.compare (n+1) ≫ K.total.d (n+1) n = (std).d (n+1) n ≫ K.compare n := by
  apply HomologicalComplex₂.total.hom_ext c
  intro i j e
  change i+j = n+1 at e
  rw [← Category.assoc, ← Category.assoc, total_d]
  change _ = (_ ≫ (HomologicalComplex₂.D₁ K c (n+1) n +
    HomologicalComplex₂.D₂ K c (n+1) n)) ≫ _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext p q
  change (K.differential n (K.compare (n+1)
    (HomologicalComplex₂.ιTotal K c i j (n+1) e x))).val p q =
    K.coordinate n p q ((K.compare n).hom
      ((HomologicalComplex₂.d₁ K c i j n + HomologicalComplex₂.d₂ K c i j n).hom x))
  rw [ι_compare, differential_apply, ModuleCat.hom_add, LinearMap.add_apply, map_add, map_add]
  exact congrArg₂ (· + ·) (compare_horizontal K e x p q).symm (compare_vertical K e x p q).symm

/-- The explicit diagonal construction is isomorphic as a chain complex
to mathlib's total complex, for every first quadrant double complex. -/
def totalIso : (std) ≅ K.total :=
  HomologicalComplex.Hom.isoOfComponents K.compareIso (by
    intro i j h
    obtain rfl : i = j+1 := h.symm
    exact K.compare_d j)

/-- Each canonical summand inclusion becomes extension by zero. -/
theorem totalIso_ι {i j n : ℕ} (e : i+j = n) (x : K.cell i j) :
    (K.totalIso.hom.f n) (HomologicalComplex₂.ιTotal K c i j n e x) = K.single e x :=
  K.ι_compare e x

end SHIGURE.Transitivity.Grid
