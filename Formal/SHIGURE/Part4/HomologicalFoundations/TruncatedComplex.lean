import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedFace

/-!
# The comparison with (C.1) in degree two

On the standard polynomial resolution the differences along the three
edges of a simplex telescope already in the relation ideal. Passing to
the conormal module and restricting to normalized chains shows that
the comparison factors through the differential image quotient.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Simplicial PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The simplicial identities for the polynomial resolution in C.1 give the
three-face identity for `difference` on each polynomial differential. -/
private theorem difference_faces_form (x : stage A 3) :
    difference A ((forms A).δ (0 : Fin 3) (form A 2 x)) +
      difference A ((forms A).δ (2 : Fin 3) (form A 2 x)) =
      difference A ((forms A).δ (1 : Fin 3) (form A 2 x)) := by
  let v := fun (i : Fin 2) (j : Fin 3) => polyFace A i (polyFace A j x)
  have h₀ : v 0 0 = v 0 1 :=
    ConcreteCategory.congr_hom ((polynomial A).δ_comp_δ_self (i := (0 : Fin 2))) x
  have h₁ : v 0 2 = v 1 0 :=
    ConcreteCategory.congr_hom ((polynomial A).δ_comp_δ (Fin.zero_le (1 : Fin 2))) x
  have h₂ : v 1 2 = v 1 1 :=
    ConcreteCategory.congr_hom ((polynomial A).δ_comp_δ_self (i := (1 : Fin 2))).symm x
  rw [face_form, face_form, face_form, difference_form, difference_form, difference_form,
    ← map_add]
  apply congrArg (Algebra.Extension.Cotangent.mk (P := presentation A 0))
  apply Subtype.ext
  change v 0 0 - v 1 0 + (v 0 2 - v 1 2) = v 0 1 - v 1 1
  rw [h₀, h₁, h₂, sub_add_sub_cancel]

/-- The free basis in C.1 extends the three-face identity for `difference`
to arbitrary forms in simplicial degree two before normalization. -/
private theorem difference_faces (y : (forms A) _⦋2⦌) :
    difference A ((forms A).δ (0 : Fin 3) y) +
      difference A ((forms A).δ (2 : Fin 3) y) =
      difference A ((forms A).δ (1 : Fin 3) y) := by
  let d : Fin 3 → (presentation A 2).CotangentSpace →ₗ[A] (presentation A 0).Cotangent :=
    fun i => (difference A).comp ((forms A).δ i).hom
  have h : d 0 + d 2 = d 1 := by
    apply (generators A 2).cotangentSpaceBasis.ext
    intro x
    rw [basis_eq]
    exact difference_faces_form A (name A 2 x)
  exact DFunLike.congr_fun h y

/-- For any commutative algebra in C.1 the comparison to the relation
module kills the image from degree two of the full cotangent complex.
The two positive faces vanish by Moore normalization. -/
theorem toRelation_d_two (w : (full A).X 2) :
    toRelation A ((full A).d 2 1 w) = 0 := by
  let y := incl (forms A) 2 w
  have hy := (incl_range (forms A) 1 y).mp ⟨w, rfl⟩
  have h₁ : (forms A).δ (1 : Fin 3) y = 0 := hy 0
  have h₂ : (forms A).δ (2 : Fin 3) y = 0 := hy 1
  have h := difference_faces A y
  rw [h₁, h₂, map_zero, add_zero] at h
  exact (congrArg (difference A) (ConcreteCategory.congr_hom (incl_d (forms A) 1) w)).trans h

end SHIGURE.Cotangent
