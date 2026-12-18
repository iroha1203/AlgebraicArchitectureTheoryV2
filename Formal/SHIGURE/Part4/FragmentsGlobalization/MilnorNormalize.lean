import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorKernel

/-! # Removing the second coordinate of a total cocycle in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Subtract the differential of a lift of the second coordinate.
The new first coordinate is both compatible and closed. -/
theorem normalize (i : ℤ) (x : Terms D r i) (y : Terms D r (i-1))
    (hx : productD D r i (i+1) x = 0)
    (he : (degreeTower D r i).phi x = productD D r (i-1) i y)
    (a : Terms D r (i-1)) (ha : (degreeTower D r (i-1)).phi a = y) :
    ∃ z : Closed (limitComplex D r) i,
      x - z.val.val = productD D r (i-1) i a := by
  have compatible : (degreeTower D r i).phi (x - productD D r (i-1) i a) = 0 := by
    have k : productD D r (i-1) i ((degreeTower D r (i-1)).phi a) =
        (degreeTower D r i).phi (productD D r (i-1) i a) :=
      DFunLike.congr_fun (prodMap_phi (degreeD D r (i-1) i)) a
    rw [map_sub,← k,ha,he,sub_self]
  let z : (degreeTower D r i).L := ⟨_,compatible⟩
  have hz : z ∈ Closed (limitComplex D r) i := by
    apply (kernel_closed D r i z).mpr
    change productD D r i (i+1) (x - productD D r (i-1) i a) = 0
    rw [map_sub,productD_squared,hx,sub_zero]
  exact ⟨⟨z,hz⟩,sub_sub_cancel x _⟩

end SHIGURE.Milnor
