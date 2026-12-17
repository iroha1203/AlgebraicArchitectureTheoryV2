import Formal.SHIGURE.Part4.Ariadne.FaceQuotientClasses

/-! # Comparison with the scoped cohomology group of Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne.FaceQuotient
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

variable (H : Frame K R)

/-- Theorem 11.8. Descend the map on closed face cochains through
the original full-scope quotient of Theorem 11.5. -/
def fromClass : L.H2 Set.univ H →+ LinearMap.ker (induced k L R lin H) :=
  QuotientAddGroup.lift
    (Cohomology.intoCycles (L.d1 R Set.univ) (L.d2 R) (L.d2_d1 Set.univ H)).range
    (cycleMap k L R lin H) (by
      rintro _ ⟨x, rfl⟩
      exact (cycle_zero k L R lin H _).mpr ((L.class2_zero_iff Set.univ H _).mpr ⟨x, rfl⟩))

/-- On each chosen representative the comparison is projection. -/
theorem fromClass_apply (z : L.Z2 R) :
    fromClass k L R lin H (L.class2 Set.univ H z) = cycleMap k L R lin H z := rfl

/-- Theorem 11.8. The kernel also gives the pre-existing additive
cohomology group, respecting every named representative. -/
def additiveEquiv : L.H2 Set.univ H ≃+ LinearMap.ker (induced k L R lin H) := by
  refine AddEquiv.ofBijective (fromClass k L R lin H) ⟨?_, ?_⟩
  · intro x y he
    obtain ⟨z, hz⟩ := Cohomology.onto (L.d1 R Set.univ) (L.d2 R) (L.d2_d1 Set.univ H) (x - y)
    change L.class2 Set.univ H z = x - y at hz
    apply sub_eq_zero.mp
    rw [← hz, ← cycle_zero k L R lin H, ← fromClass_apply, hz, map_sub, he, sub_self]
  · intro v
    obtain ⟨z, rfl⟩ := includeCycle_surjective k L R lin H v
    exact ⟨L.class2 Set.univ H z, rfl⟩

end SHIGURE.Ariadne.FaceQuotient
