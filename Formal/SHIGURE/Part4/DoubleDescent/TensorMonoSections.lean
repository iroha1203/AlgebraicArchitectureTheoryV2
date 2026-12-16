import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoQuotient
import Formal.SHIGURE.Part2.Schemes.FppfDescentBaseChange
import Formal.SHIGURE.Part2.Schemes.AffineLocalModuleMonomorphisms
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Flat pullback of an inclusion on the affine section modules -/

noncomputable section
namespace SHIGURE.TensorMono
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent Scheme.Modules
universe u
variable {X Y : Scheme.{u}} {M N : X.Modules}

/-- Evaluation at an open preserves the monicity of a sheaf map. -/
theorem sections_injective (j : M ⟶ N) [Mono j] (U : X.Opens) :
    Function.Injective (j.val.app (op U)).hom := by
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf (op U)
  let a : (M : SheafOfModules.{u} X.ringCatSheaf) ⟶
      (N : SheafOfModules.{u} X.ringCatSheaf) := j
  haveI : Mono a := inferInstanceAs (Mono j)
  exact (ModuleCat.mono_iff_injective (E.map a)).mp inferInstance

/-- On an affine open over an affine open the pulled-back map is
injective by flatness of the scalar extension of section rings. -/
theorem flat_sections (f : Y ⟶ X) [Flat f] (hM : IsQuasiCoherentModule M)
    (hN : IsQuasiCoherentModule N) (j : M ⟶ N) [Mono j]
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    Function.Injective (((pullback f).map j).val.app (op V.1)).hom := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Module.Flat Γ(X, U.1) Γ(Y, V.1) := f.flat_appLE U.property V.property inside
  letI : Module Γ(X, U.1) (((pullback f).obj M).val.obj (op V.1)) :=
    Module.compHom _ (f.appLE U.1 V.1 inside).hom
  letI : Module Γ(X, U.1) (((pullback f).obj N).val.obj (op V.1)) :=
    Module.compHom _ (f.appLE U.1 V.1 inside).hom
  letI : IsScalarTower Γ(X, U.1) Γ(Y, V.1)
      (((pullback f).obj M).val.obj (op V.1)) := IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower Γ(X, U.1) Γ(Y, V.1)
      (((pullback f).obj N).val.obj (op V.1)) := IsScalarTower.of_compHom _ _ _
  exact injective_of_flat_isBaseChange
    (affinePullbackSectionsMap f M U V inside)
    (affinePullbackSectionsMap f N U V inside)
    (affinePullbackSections_isBaseChange f M hM U V inside)
    (affinePullbackSections_isBaseChange f N hN U V inside)
    (j.val.app (op U.1)).hom (sections_injective j _)
    (((pullback f).map j).val.app (op V.1)).hom
    (affinePullbackSectionsMap_naturality f j U V inside)

end SHIGURE.TensorMono
