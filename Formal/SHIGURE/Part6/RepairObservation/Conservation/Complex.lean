import Formal.SHIGURE.Part6.RepairObservation.Conservation.Vertices
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Frozen
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldImages
import Formal.SHIGURE.Part4.Ariadne.FreezeParameterAut

/-! # Reidentification parameters and automorphisms in Theorem 21.17

## Implementation notes

The inverse image defining degree zero identifies the parameter factor.
For automorphisms we additionally keep the actual comparison of Theorem
11.23 on repairs, so its map on degree zero has zero lost parameter.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)

/-- Scope membership for the vertex differential is an inverse image. -/
theorem inverse_image (b : L.C0 R Set.univ) :
    b ∈ (L.inc0 R (Set.subset_univ S)).range ↔
      L.d0 R Set.univ b ∈ allowed L R (Set.subset_univ S) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨L.d0 R S a, rfl⟩
  · exact lift_vertex L R (Set.subset_univ S) b

/-- The first successive quotient of the integral filtration, from the
original additive quotient of reidentification parameters. -/
def groupParameters (R : Selection p q X) :
    (L.C0 R Set.univ ⧸ (L.inc0 R (Set.subset_univ S)).range) ≃ₗ[ℤ]
      layer (L.inc1 R (Set.subset_univ S)).toIntLinearMap.range
        (L.d0 R Set.univ).toIntLinearMap.range :=
  parameterEquiv _ (L.d0 R Set.univ).toIntLinearMap
    (L.inc0 R (Set.subset_univ S)).toIntLinearMap (inverse_image L S)

/-- The unchanged automorphisms contribute zero to the parameter layer. -/
theorem automorphism_zero {H : Frame K R} (a : Repair H L S) (f : Aut a) :
    groupParameters L S R (QuotientAddGroup.mk
      ((((repairInclusion L H (Set.subset_univ S)).obj a).autH0Equiv
        (unchanged L (Set.subset_univ S) a f)).toAdd.val)) = 0 := by
  apply (map_eq_zero_iff _ (groupParameters L S R).injective).mpr
  exact (map_eq_zero_iff _ (parameters L R (Set.subset_univ S)).injective).mp
    (aut_zero L (Set.subset_univ S) a f)

variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The quotient of actual reidentification parameter spaces in the field case. -/
abbrev Parameters :=
  vertices L k lin Set.univ ⧸ (includeVertices L (Set.subset_univ S) k lin).range

/-- Linear identification of the first layer with the parameter quotient. -/
def fieldParameters :
    Parameters L S k lin ≃ₗ[k]
      layer (permission L (R := R) S k) (vertexD L k lin Set.univ).range :=
  parameterEquiv _ (vertexD L k lin Set.univ) (includeVertices L (Set.subset_univ S) k lin)
    (inverse_image L S)

/-- Unlike the parameter space, the degree-zero cohomology does not shrink. -/
def unchangedH0 :
    (vertexD L k lin S).ker ≃ₗ[k] (vertexD L k lin Set.univ).ker :=
  { L.incH0 R (Set.subset_univ S) with map_smul' := fun _ _ => rfl }

/-- Scope enlargement keeps every vertex entry of a stabilizing label. -/
theorem unchangedH0_apply (b : (vertexD L k lin S).ker) :
    (unchangedH0 L S k lin b).val.val = b.val.val := rfl

end SHIGURE.Ariadne.Conservation
