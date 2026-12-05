import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientSheaf
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeSheafPullback
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSectionsMonoidal

/-! # Arbitrary pullback of actual bounded symmetric coefficient sheaves

The comparison uses the existing tensor, finite coproduct and dual
comparisons and the canonical degree comparison. No flatness condition is
imposed on the scheme morphism.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent MinimalScheme

variable {X Y : Scheme.{u}}

/-- The original input dual and every homogeneous degree commute with arbitrary pullback. -/
def symmetricDualDegreePullbackIso (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (symmetricDegreeSheaf (dualModule E) n) ≅
      symmetricDegreeSheaf (dualModule ((Scheme.Modules.pullback f).obj E)) n :=
  symmetricDegreePullbackIso f (dualModule E) (dualModule_isFiniteLocallyFree E hE) n ≪≫
    (symmetricDegreeSheafFunctor Y n).mapIso (dualModulePullbackIso f E hE)

/-- The whole finite sum, retaining every original degree, commutes with arbitrary pullback. -/
def boundedSymmetricDualSheafPullbackIso (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (boundedSymmetricDualSheaf E d) ≅
      boundedSymmetricDualSheaf ((Scheme.Modules.pullback f).obj E) d :=
  PreservesCoproduct.iso (Scheme.Modules.pullback f)
      (fun i : ULift.{u} (Fin (d+1)) => symmetricDegreeSheaf (dualModule E) i.down.val) ≪≫
    Sigma.mapIso (fun i : ULift.{u} (Fin (d+1)) => symmetricDualDegreePullbackIso f E hE i.down.val)

/-- The actual coefficient sheaf commutes with every scheme pullback, including nonflat ones. -/
def symmetricCoefficientPullbackIso (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (symmetricCoefficientSheaf E F d) ≅
      symmetricCoefficientSheaf ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) d :=
  quasiCoherentPullbackTensorIso f hF.quasiCoherent
      (boundedSymmetricDualSheaf_finiteLocallyFree E hE d).quasiCoherent ≪≫
    tensorModuleIso (Iso.refl _) (boundedSymmetricDualSheafPullbackIso f E hE d)

/-- On related affine opens, the dual-degree comparison retains every actual generator. -/
theorem symmetricDualDegreePullbackIso_affine_pure (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (n : ℕ)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (a : ULift.{u} (Fin n) → (dualModule E).val.obj (op U.1)) :
    (symmetricDualDegreePullbackIso f E hE n).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) n) U V inside
          (symmetricDegreePure (dualModule E) n (op U.1) a)) =
      symmetricDegreePure (dualModule ((Scheme.Modules.pullback f).obj E)) n (op V.1)
        (fun i => (dualModulePullbackIso f E hE).hom.val.app (op V.1)
          (affinePullbackSectionsMap f (dualModule E) U V inside (a i))) := by
  change (symmetricDegreeSheafMap (dualModulePullbackIso f E hE).hom n).val.app (op V.1)
      ((symmetricDegreePullbackMap f (dualModule E) n).val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) n) U V inside
          (symmetricDegreePure (dualModule E) n (op U.1) a))) = _
  rw [symmetricDegreePullbackMap_affine_pure, symmetricDegreeSheafMap_pure]

/-- The finite-sum comparison keeps the original degree inclusion. -/
theorem boundedSymmetricDualSheafPullbackIso_inclusion (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) (i : Fin (d + 1)) :
    (Scheme.Modules.pullback f).map (symmetricDegreeBoundedInclusion E d i) ≫
        (boundedSymmetricDualSheafPullbackIso f E hE d).hom =
      (symmetricDualDegreePullbackIso f E hE i.val).hom ≫
        symmetricDegreeBoundedInclusion ((Scheme.Modules.pullback f).obj E) d i := by
  have hp : (PreservesCoproduct.iso (Scheme.Modules.pullback f)
      (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)).hom =
      inv (sigmaComparison (Scheme.Modules.pullback f)
        (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)) := by
    apply (cancel_mono (sigmaComparison (Scheme.Modules.pullback f)
      (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val))).mp
    rw [IsIso.inv_hom_id]
    simpa only [PreservesCoproduct.inv_hom] using
      (PreservesCoproduct.iso (Scheme.Modules.pullback f)
        (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)).hom_inv_id
  rw [boundedSymmetricDualSheafPullbackIso, Iso.trans_hom, hp]
  change (Scheme.Modules.pullback f).map
      (Sigma.ι (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val) ⟨i⟩) ≫
      inv (sigmaComparison (Scheme.Modules.pullback f)
        (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)) ≫
      CategoryTheory.Limits.Sigma.map (fun j : ULift.{u} (Fin (d + 1)) =>
        (symmetricDualDegreePullbackIso f E hE j.down.val).hom) = _
  rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_map]
  rfl

/-- Actual affine sections of the bounded sum retain the named degree and all dual factors. -/
theorem boundedSymmetricDualSheafPullbackIso_affine_pure (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) (i : Fin (d + 1))
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (a : ULift.{u} (Fin i.val) → (dualModule E).val.obj (op U.1)) :
    (boundedSymmetricDualSheafPullbackIso f E hE d).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (boundedSymmetricDualSheaf E d) U V inside
          ((symmetricDegreeBoundedInclusion E d i).val.app (op U.1)
            (symmetricDegreePure (dualModule E) i.val (op U.1) a))) =
      (symmetricDegreeBoundedInclusion ((Scheme.Modules.pullback f).obj E) d i).val.app (op V.1)
        (symmetricDegreePure (dualModule ((Scheme.Modules.pullback f).obj E)) i.val (op V.1)
          (fun j => (dualModulePullbackIso f E hE).hom.val.app (op V.1)
            (affinePullbackSectionsMap f (dualModule E) U V inside (a j)))) := by
  have hn := affinePullbackSectionsMap_naturality f (symmetricDegreeBoundedInclusion E d i)
    U V inside (symmetricDegreePure (dualModule E) i.val (op U.1) a)
  have hc := congrArg
    (fun k => k.val.app (op V.1)
      (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) i.val) U V inside
        (symmetricDegreePure (dualModule E) i.val (op U.1) a)))
    (boundedSymmetricDualSheafPullbackIso_inclusion f E hE d i)
  change (boundedSymmetricDualSheafPullbackIso f E hE d).hom.val.app (op V.1)
      (((Scheme.Modules.pullback f).map (symmetricDegreeBoundedInclusion E d i)).val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) i.val) U V inside
          (symmetricDegreePure (dualModule E) i.val (op U.1) a))) =
    (symmetricDegreeBoundedInclusion ((Scheme.Modules.pullback f).obj E) d i).val.app (op V.1)
      ((symmetricDualDegreePullbackIso f E hE i.val).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) i.val) U V inside
          (symmetricDegreePure (dualModule E) i.val (op U.1) a))) at hc
  rw [hn, symmetricDualDegreePullbackIso_affine_pure] at hc
  exact hc

/-- The actual coefficient comparison transports a pure affine coefficient
by the original output unit and the canonical finite-dual comparison. -/
theorem symmetricCoefficientPullbackIso_affine_pure (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (i : Fin (d + 1)) (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (y : F.val.obj (op U.1))
    (a : ULift.{u} (Fin i.val) → (dualModule E).val.obj (op U.1)) :
    (symmetricCoefficientPullbackIso f E F hE hF d).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricCoefficientSheaf E F d) U V inside
          (symmetricCoefficientPure E F d i (op U.1) y a)) =
      symmetricCoefficientPure ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F)
        d i (op V.1) (affinePullbackSectionsMap f F U V inside y)
        (fun j => (dualModulePullbackIso f E hE).hom.val.app (op V.1)
          (affinePullbackSectionsMap f (dualModule E) U V inside (a j))) := by
  change (tensorModuleMap (𝟙 ((Scheme.Modules.pullback f).obj F))
      (boundedSymmetricDualSheafPullbackIso f E hE d).hom).val.app (op V.1)
      ((pullbackTensorMap f F (boundedSymmetricDualSheaf E d)).val.app (op V.1)
        (affinePullbackSectionsMap f (tensorModule F (boundedSymmetricDualSheaf E d)) U V inside
          (tensorModulePure F (boundedSymmetricDualSheaf E d) (op U.1) y
            ((symmetricDegreeBoundedInclusion E d i).val.app (op U.1)
              (symmetricDegreePure (dualModule E) i.val (op U.1) a))))) = _
  rw [affinePullbackSectionsMap_tensor_pure, tensorModuleMap_pure]
  change tensorModulePure ((Scheme.Modules.pullback f).obj F)
      (boundedSymmetricDualSheaf ((Scheme.Modules.pullback f).obj E) d) (op V.1)
      (affinePullbackSectionsMap f F U V inside y)
      ((boundedSymmetricDualSheafPullbackIso f E hE d).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (boundedSymmetricDualSheaf E d) U V inside
          ((symmetricDegreeBoundedInclusion E d i).val.app (op U.1)
            (symmetricDegreePure (dualModule E) i.val (op U.1) a)))) = _
  rw [boundedSymmetricDualSheafPullbackIso_affine_pure]
  rfl

end SHIGURE.PolynomialRealizations
