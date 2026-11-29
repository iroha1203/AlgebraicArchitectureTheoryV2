import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullbackSections
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback
import Formal.SHIGURE.Part2.Schemes.ModuleTensorCoherence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Actual affine pullback sections of units, sums, and pure tensors

The comparisons are computed from the native pullback adjunction and actual
sheaf restrictions. The equations hold for arbitrary scheme morphisms and
module sheaves, and the coproduct index is an arbitrary small type.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
universe u

/-- Evaluation of composition is fixed before substituting native coproduct
comparisons or pullback objects. -/
private theorem moduleComp_apply {X : Scheme.{u}} {M N P : X.Modules}
    (a : M ⟶ N) (b : N ⟶ P) (W : X.Opens) (x : M.val.obj (op W)) :
    (a ≫ b).val.app (op W) x = b.val.app (op W) (a.val.app (op W) x) := rfl

variable {X Y : Scheme.{u}}

/-- The actual nullary comparison pulls every affine scalar through the
original map of section rings. No presentation or flatness is required. -/
theorem affinePullbackSectionsMap_unit (f : Y ⟶ X)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (r : Γ(X, U.1)) :
    (RealizationFamilies.unitModulePullbackIso f).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (unitModule X) U V inside r) =
      (f.appLE U.1 V.1 inside).hom r := by
  have normalized := RealizationFamilies.unitModulePullbackIso_homEquiv f
  rw [Adjunction.homEquiv_apply] at normalized
  have h : (RealizationFamilies.unitModulePullbackIso f).hom.val.app (op (f ⁻¹ᵁ U.1))
      (((pullbackPushforwardAdjunction f).unit.app (unitModule X)).val.app (op U.1) r) =
        (f.app U.1) r :=
    congrArg (fun q => q.val.app (op U.1) r) normalized
  rw [affinePullbackSectionsMap_apply]
  exact (PresheafOfModules.naturality_apply
    (RealizationFamilies.unitModulePullbackIso f).hom.val (homOfLE inside).op
      (((pullbackPushforwardAdjunction f).unit.app (unitModule X)).val.app (op U.1) r)).trans
        (congrArg (fun z => Y.presheaf.map (homOfLE inside).op z) h)

/-- The actual inverse coproduct comparison preserves every original
summand name after affine pullback. The index type is arbitrary. -/
theorem affinePullbackSectionsMap_sigma_ι (f : Y ⟶ X) {ι : Type u}
    (M : ι → X.Modules) (i : ι)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : (M i).val.obj (op U.1)) :
    (inv (sigmaComparison (Scheme.Modules.pullback f) M)).val.app (op V.1)
        (affinePullbackSectionsMap f (∐ M) U V inside
          ((Sigma.ι M i).val.app (op U.1) x)) =
      (Sigma.ι (fun j => (Scheme.Modules.pullback f).obj (M j)) i).val.app (op V.1)
        (affinePullbackSectionsMap f (M i) U V inside x) := by
  have hn := affinePullbackSectionsMap_naturality f (Sigma.ι M i) U V inside x
  have hs := congrArg
    (fun q : (Scheme.Modules.pullback f).obj (M i) ⟶
        ∐ (fun j => (Scheme.Modules.pullback f).obj (M j)) =>
      q.val.app (op V.1) (affinePullbackSectionsMap f (M i) U V inside x))
    (map_ι_comp_inv_sigmaComparison (Scheme.Modules.pullback f) M i)
  exact (congrArg
    ((inv (sigmaComparison (Scheme.Modules.pullback f) M)).val.app (op V.1)) hn.symm).trans
    ((moduleComp_apply ((Scheme.Modules.pullback f).map (Sigma.ι M i))
      (inv (sigmaComparison (Scheme.Modules.pullback f) M)) V.1
        (affinePullbackSectionsMap f (M i) U V inside x)).symm.trans hs)

/-- The actual tensor comparison carries affine pullback of a pure tensor
to the pure tensor of its two actual affine pullbacks. -/
theorem affinePullbackSectionsMap_tensor_pure (f : Y ⟶ X) (M N : X.Modules)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (m : M.val.obj (op U.1)) (n : N.val.obj (op U.1)) :
    (pullbackTensorMap f M N).val.app (op V.1)
        (affinePullbackSectionsMap f (tensorModule M N) U V inside
          (tensorModulePure M N (op U.1) m n)) =
      tensorModulePure ((Scheme.Modules.pullback f).obj M)
        ((Scheme.Modules.pullback f).obj N) (op V.1)
        (affinePullbackSectionsMap f M U V inside m)
        (affinePullbackSectionsMap f N U V inside n) := by
  simp only [affinePullbackSectionsMap_apply]
  have hn := PresheafOfModules.naturality_apply (pullbackTensorMap f M N).val
    (homOfLE inside).op
    (((pullbackPushforwardAdjunction f).unit.app (tensorModule M N)).val.app (op U.1)
      (tensorModulePure M N (op U.1) m n))
  have hp := congrArg
    ((tensorModule ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N)).val.map (homOfLE inside).op)
    (pullbackTensorMap_unit_pure f M N (op U.1) m n)
  exact hn.trans (hp.trans (tensorModulePure_restrict
    ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) (homOfLE inside).op
      (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) m)
      (((pullbackPushforwardAdjunction f).unit.app N).val.app (op U.1) n)))

end SHIGURE.SchemeDescent
