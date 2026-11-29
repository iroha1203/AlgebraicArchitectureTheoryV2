import Formal.SHIGURE.Part2.Schemes.AlgebraOperations

/-! # A nondegenerate negative example for module algebra operations

The actual structure-sheaf line on `Spec ℤ` admits zero unit and
multiplication maps as operation data. Its nonzero global section shows
that the separate commutative-ring predicate fails.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped TensorProduct

noncomputable section

/-- Zero unit and multiplication on the actual structure-sheaf line over
`Spec ℤ`. This supplies operation data without imposing the ring equations. -/
def zeroModuleAlgebraOperations :
    ModuleAlgebraOperations (unitModule (Spec (CommRingCat.of ℤ))) :=
  ⟨0, 0⟩

/-- The zero operations fail `one_product` on the original section corresponding
to `1 : ℤ`, so operation data alone does not imply the ring predicate in B.5. -/
theorem zeroModuleAlgebraOperations_not_isCommRing :
    ¬zeroModuleAlgebraOperations.IsCommRing := by
  intro h
  have bad := h.one_product (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv (1 : ℤ))
  have one_eq : zeroModuleAlgebraOperations.one (op ⊤) = 0 := rfl
  rw [one_eq] at bad
  have eq : (0 : Γ(Spec (CommRingCat.of ℤ), ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv (1 : ℤ) := by
    simpa only [ModuleAlgebraOperations.product, TensorProduct.zero_tmul, map_zero] using bad
  have ringEq := congrArg (fun z : Γ(Spec (CommRingCat.of ℤ), ⊤) =>
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom z) eq
  have impossible : (0 : ℤ) = 1 := by
    simpa only [map_zero, Iso.inv_hom_id_apply] using ringEq
  exact zero_ne_one impossible

end

end SHIGURE.SchemeDescent
