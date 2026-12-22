import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestSplitting
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTest
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTensorGraphs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates

/-! # Naturality of the scalar-extension comparison on all scheme tests

## Implementation notes

Use the composition formula for the units of the two pullback adjunctions
before comparing tensor products. On pure tensors only semilinearity and
this composition are needed. The statement for arbitrary scheme points
then follows by the top-section equivalence. The last statement identifies
all linear comparison actions, including rectangular maps.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R} {X Y Z : Scheme.{u}}

/-- The homomorphism on test algebras induced by a map of schemes over Spec R. -/
abbrev testMap {g : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of R)} (t : Over.mk q ⟶ Over.mk g) :
    testAlgebra g →ₐ[R] testAlgebra q :=
  globalSectionsMap t

/-- Unit sections for a composite scheme map agree via the actual module compositor. -/
theorem pullUnit_comp (g : Y ⟶ X) (f : Z ⟶ Y) (E : X.Modules) (x : E.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app E).val.app (op ⊤)
      (pullUnit f ((Scheme.Modules.pullback g).obj E) (pullUnit g E x)) =
        pullUnit (f ≫ g) E x := by
  let e := (Scheme.Modules.pullbackComp f g).app E
  have h : e.inv.val.app (op ⊤) (pullUnit (f ≫ g) E x) =
      pullUnit f ((Scheme.Modules.pullback g).obj E) (pullUnit g E x) :=
    congrArg (fun a => a.val.app (op ⊤) x) (pullbackComp_inv_unit g f E)
  rw [← h]
  exact congrArg (fun a => a.val.app (op ⊤) (pullUnit (f ≫ g) E x)) e.inv_hom_id

/-- The actual semilinear map carrying sections to a new test. -/
def pullSections (g : X ⟶ Spec (.of R)) (f : Y ⟶ X) (M : ModuleCat.{u} R) :
    Sections g M →ₛₗ[f.appTop.hom] Sections (f ≫ g) M :=
  (((Scheme.Modules.pullbackComp f g).hom.app (sheaf M)).val.app (op ⊤)).hom.comp
    (pullUnit f ((Scheme.Modules.pullback g).obj (sheaf M)))

/-- Pulling a test section of an original element gives its new test section. -/
theorem pullSections_testSection (g : X ⟶ Spec (.of R)) (f : Y ⟶ X) (m : M) :
    pullSections g f M (testSection g M m) = testSection (f ≫ g) M m :=
  pullUnit_comp g f (sheaf M) (baseSection M m)

/-- The section comparison commutes with all changes of test, on arbitrary tensor inputs. -/
theorem pullSections_sectionMap (g : X ⟶ Spec (.of R)) (f : Y ⟶ X)
    (x : testAlgebra g ⊗[R] M) :
    pullSections g f M (sectionMap g M x) =
      sectionMap (f ≫ g) M (push M (testMap (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [sectionMap_tmul, push_tmul, sectionMap_tmul]
    change pullSections g f M ((show Γ(X, ⊤) from s) • testSection g M m) =
      f.appTop.hom s • testSection (f ≫ g) M m
    rw [LinearMap.map_smulₛₗ, pullSections_testSection]

variable [Module.Finite R M] [Module.Projective R M]

/-- The pullback on module points is exactly the extension of scalar coordinates. -/
theorem pointEquiv_pullback (g : X ⟶ Spec (.of R)) (f : Y ⟶ X)
    (x : testAlgebra g ⊗[R] M) :
    modulePointPullback g f (sheaf M) (pointEquiv g M x) =
      pointEquiv (f ≫ g) M (push M (testMap (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)) x) := by
  apply (modulePointTopEquiv (sheaf M) (f ≫ g)).injective
  rw [modulePointPullback_top, pointEquiv_top, pointEquiv_top]
  exact pullSections_sectionMap g f x

/-- The same rule over a triangle that commutes by a specified equality of base maps. -/
theorem pointEquiv_over {g : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of R)}
    (t : Over.mk q ⟶ Over.mk g) (x : testAlgebra g ⊗[R] M) :
    modulePointPullbackOver t (sheaf M) (pointEquiv g M x) =
      pointEquiv q M (push M (testMap t) x) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change Y ⟶ X at f
  change f ≫ g = q at hf
  subst q
  rw [modulePointPullbackOver_homMk]
  exact pointEquiv_pullback g f x

variable [Module.Finite R N] [Module.Projective R N]

/-- Theorem 22.2a(3). Every linear map of projective carriers acts on all
genuine test points by precisely its scalar extension. -/
theorem pointEquiv_map (g : X ⟶ Spec (.of R)) (k : M ⟶ N) (x : testAlgebra g ⊗[R] M) :
    pointEquiv g M x ≫ (Scheme.Modules.pullback g).map ((tilde.functor (.of R)).map k) =
      pointEquiv g N (k.hom.baseChange (testAlgebra g) x) := by
  apply (modulePointTopEquiv (sheaf N) g).injective
  change sectionAction g k (modulePointTopEquiv (sheaf M) g (pointEquiv g M x)) = _
  rw [pointEquiv_top, pointEquiv_top]
  exact sectionMap_map g k x

end

end SHIGURE.Reconstruction.ProjectiveTests
