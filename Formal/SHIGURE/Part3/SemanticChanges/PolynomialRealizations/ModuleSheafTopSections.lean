import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Global module-sheaf sections on the top open

The original compatible-section equivalence is independent of module-point
pullback and polynomial coordinates. This leaf keeps that reusable equivalence
available without the tensor realization imports.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite
variable {X : Scheme.{u}}

/-- Compatible sections of an actual module sheaf are exactly its section
on the top open; the inverse uses the original restriction maps. -/
def moduleSectionsTopEquiv (M : X.Modules) : M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun x := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op x)
    (fun {U V} i => by
      change M.val.map i (M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op x) =
        M.val.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op x
      rw [← M.val.map_comp_apply]
      exact congrArg (fun j : op (⊤ : X.Opens) ⟶ V => M.val.map j x)
        (Subsingleton.elim _ _))
  left_inv s := PresheafOfModules.sections_ext _ _ (fun U =>
    s.property (homOfLE (show U.unop ≤ ⊤ from le_top)).op)
  right_inv x := by
    change M.val.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_rfl)).op x = x
    have hi : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_rfl)).op = 𝟙 (op ⊤) :=
      Subsingleton.elim _ _
    rw [hi, M.val.map_id]
    rfl

end SHIGURE.PolynomialRealizations
