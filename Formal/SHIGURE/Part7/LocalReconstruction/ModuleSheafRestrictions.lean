import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafQuasiCoherent
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphBaseChange
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSections

/-! # Restriction to affine opens and the mode 1 coefficient change

## Implementation notes

Take any affine opens U, V related by a scheme morphism. After quotienting
the free module on the sections over U by the three mode 1 relations, a
generator maps to the pullback of the original section restricted to V.
The comparison is natural for every linear map of quasi-coherent carriers.
For the identity scheme morphism this gives ordinary affine restriction.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open ModuleGraphs PresentedExtension

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {A B : Table X}
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)

/-- The presentation by formal sections, evaluated on the actual target
table of the arbitrary scheme pullback. -/
def affineComparison (h : QuasiCoherent A) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    Presented Γ(X, U.1) Γ(Y, V.1) (A.localData U.1).assemble ≃ₗ[Γ(Y, V.1)]
      (((pullback f).obj A).localData V.1).assemble := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  exact (tensorEquiv Γ(X, U.1) Γ(Y, V.1) (A.localData U.1).assemble).trans
    ((affinePullbackSectionsEquiv f (assemble A) ((quasiCoherent_iff A).mp h) U V inside).trans
      ((sectionFunctor V.1).mapIso (comparison f A).symm).toLinearEquiv)

/-- Each primitive generator evaluates by the adjunction unit followed by
the actual restriction, with no choice of basis. -/
theorem affineComparison_point (h : QuasiCoherent A) (x : A.carrier U.1) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    affineComparison f U V inside h (point Γ(X, U.1) Γ(Y, V.1) (A.localData U.1).assemble x) =
      affinePullbackSectionsMap f (assemble A) U V inside x := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  let E := affinePullbackSectionsEquiv f (assemble A) ((quasiCoherent_iff A).mp h) U V inside
  have e := (congrArg E
    (tensorEquiv_point (R := Γ(X, U.1)) (M := (A.localData U.1).assemble) Γ(Y, V.1) x)).trans
      (affinePullbackSectionsEquiv_unit f (assemble A) ((quasiCoherent_iff A).mp h) U V inside x)
  exact (congrArg ((comparison f A).inv.app V.1) e).trans
    (cast_apply (assemble_pullback f A).symm V.1 _ _ HEq.rfl)

/-- A linear map commutes with the actual pullback of a section to a
smaller open in the source scheme. -/
private theorem point_naturality {M N : X.Modules} (p : M ⟶ N) (x : Γ(M, U.1)) :
    ((Scheme.Modules.pullback f).map p).app V.1
      (affinePullbackSectionsMap f M U V inside x) =
    affinePullbackSectionsMap f N U V inside (p.app U.1 x) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
  have h := congrArg (fun m => m.val.app (op U.1) x) (η.naturality p)
  have e := PresheafOfModules.naturality_apply ((Scheme.Modules.pullback f).map p).val
    (homOfLE inside).op ((η.app M).val.app (op U.1) x)
  exact e.trans (congrArg (((Scheme.Modules.pullback f).obj N).presheaf.map
    (homOfLE inside).op) h.symm)

/-- The recovered affine coefficient change is natural on all linear
comparisons. Checking at the generators determines the quotient map. -/
theorem affineComparison_natural (h : QuasiCoherent A) (k : QuasiCoherent B) (p : A ⟶ B) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    (Local.linear (component ((pullback f).map p) V.1)).comp
        (affineComparison f U V inside h).toLinearMap =
      (affineComparison f U V inside k).toLinearMap.comp
        (PresentedExtension.map Γ(Y, V.1) (Local.linear (component p U.1))) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  apply PresentedExtension.hom_ext Γ(Y, V.1)
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, PresentedExtension.map_point,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, affineComparison_point, affineComparison_point]
  exact (pullback_map_apply f p V.1 _).trans
    (point_naturality f U V inside (assembleMap p) x)

end SHIGURE.Reconstruction.ModuleSheaf
