import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCompareClasses
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiQuotient

/-! # Transport of the full obstruction set in Theorem 12.16(4)

## Implementation notes

The correction bijection transports all attainable classes. We use
the three images of the mixed maps directly for the indeterminacy,
since the set of differences is empty when corrections do not exist.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι]
open scoped DualNumber
variable {κ : Type u} [Fintype κ] (U : Generators k A κ)
  (u v w : Tangent S) (a b d : Tangent U)
  (h : direction S u = direction U a) (j : direction S v = direction U b)
  (l : direction S w = direction U d)

include h j l

/-- Every attainable class transfers in both directions. -/
theorem compare_set :
    Based.compare U S '' attainable S u v w = attainable U a b d := by
  ext r
  constructor
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    exact ⟨_,(compare_residual S U u v w a b d c _
      (match_point S U u v w a b d h j l c).symm).symm⟩
  · rintro ⟨e,rfl⟩
    obtain ⟨c,he,_⟩ := match_lower U S a b d u v w h.symm j.symm l.symm e
    exact ⟨_,⟨c,rfl⟩,compare_residual S U u v w a b d c e he⟩

/-- Transport all three independent images, even for directions
with an empty set of attainable classes. -/
theorem compare_ambiguity :
    (ambiguity S u v w).map ((Based.compare U S).restrictScalars k).toLinearMap =
      ambiguity U a b d := by
  ext r
  rw [mem_ambiguity]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨x,y,z,rfl⟩ := (mem_ambiguity S u v w t).mp ht
    obtain ⟨p,hp,_⟩ := direction_unique U _ (direction_base S x)
    obtain ⟨q,hq,_⟩ := direction_unique U _ (direction_base S y)
    obtain ⟨s,hs,_⟩ := direction_unique U _ (direction_base S z)
    refine ⟨p,q,s,?_⟩
    change _ = Based.compare U S _
    rw [map_add,map_add,compare_mixed S U u z a s h hs.symm,
      compare_mixed S U v y b q j hq.symm,compare_mixed S U w x d p l hp.symm]
  · rintro ⟨p,q,s,rfl⟩
    obtain ⟨x,hx,_⟩ := direction_unique S _ (direction_base U p)
    obtain ⟨y,hy,_⟩ := direction_unique S _ (direction_base U q)
    obtain ⟨z,hz,_⟩ := direction_unique S _ (direction_base U s)
    refine ⟨_,(mem_ambiguity S u v w _).mpr ⟨x,y,z,rfl⟩,?_⟩
    change Based.compare U S _ = _
    rw [map_add,map_add,compare_mixed S U u z a s h hz,
      compare_mixed S U v y b q j hy,compare_mixed S U w x d p l hx]

end SHIGURE.Mixed
