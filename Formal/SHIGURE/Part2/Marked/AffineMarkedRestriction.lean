import Formal.SHIGURE.Part2.Marked.AffineMarkedPullbackComparison

/-! # Restriction of actual affine marked sections

For any two nested affine opens of an arbitrary scheme, the actual
restriction of a quasi-coherent marked realization is scalar extension.
The comparison retains all primitive operations and the original marking.

## Implementation notes

We specialize geometric pullback to the identity scheme map and compose
with its canonical identity constraint. Its unit normalization identifies
the resulting map with the original sheaf restriction, without choosing
coefficient presentations or a new marking.
-/

universe u

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped TensorProduct

noncomputable section
variable {X : Scheme.{u}}

/-- The identity pullback comparison sends its actual section unit to the
original sheaf restriction. This normalizes affine restriction comparisons. -/
theorem affinePullbackSectionsMap_id (M : X.Modules)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1)
    (x : M.val.obj (op U.1)) :
    ((Scheme.Modules.pullbackId X).hom.app M).val.app (op V.1)
      (affinePullbackSectionsMap (𝟙 X) M U V inside x) =
        M.presheaf.map (homOfLE inside).op x := by
  have h := pullbackId_homEquiv M
  rw [Adjunction.homEquiv_apply] at h
  have unit := congrArg (fun q => q.val.app (op U.1) x) h
  have natural := congrArg (fun q => q
    (((pullbackPushforwardAdjunction (𝟙 X)).unit.app M).val.app (op U.1) x))
    (((Scheme.Modules.pullbackId X).hom.app M).val.naturality (homOfLE inside).op)
  change _ = x at unit
  change _ = _ at natural
  exact natural.trans (congrArg (M.presheaf.map (homOfLE inside).op) unit)

/-- Named free-section coordinates commute with the original sheaf
restriction, so each selected generator keeps its coordinate name. -/
theorem freeModuleSheafSectionsEquiv_restrict (U V : X.Opens) (inside : V ≤ U)
    (n : ℕ) (x : (SheafOfModules.free (R := X.ringCatSheaf)
      (ULift.{u} (Fin n))).val.obj (op U)) :
    freeModuleSheafSectionsEquiv X V n
      ((SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))).val.map
        (homOfLE inside).op x) =
      fun a => X.presheaf.map (homOfLE inside).op (freeModuleSheafSectionsEquiv X U n x a) := by
  funext a
  let q := (freeSheafProductIso X n).hom ≫
    CategoryTheory.Limits.Pi.π
      (fun _ : ULift.{u} (Fin n) => SheafOfModules.unit X.ringCatSheaf) ⟨a⟩
  exact congrArg (fun m => m x) (q.val.naturality (homOfLE inside).op)

/-- Inverse named free coordinates carry coordinatewise coefficient
restriction to the actual original free-sheaf restriction. -/
theorem freeModuleSheafSectionsEquiv_symm_restrict (U V : X.Opens) (inside : V ≤ U)
    (n : ℕ) (x : Fin n → Γ(X, U)) :
    (freeModuleSheafSectionsEquiv X V n).symm
      (fun a => X.presheaf.map (homOfLE inside).op (x a)) =
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))).val.map
        (homOfLE inside).op ((freeModuleSheafSectionsEquiv X U n).symm x) := by
  apply (freeModuleSheafSectionsEquiv X V n).injective
  rw [LinearEquiv.apply_symm_apply, freeModuleSheafSectionsEquiv_restrict,
    LinearEquiv.apply_symm_apply]

end
end SHIGURE.SchemeDescent

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped TensorProduct

noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable {X : Scheme.{u}} {b : X ⟶ Spec (CommRingCat.of k)}

/-- Scalar extension along an affine inclusion is the original affine
section realization, with every primitive operation preserved. -/
def schemeMarkedAffineSectionsRestrictionIso
    (A : SchemeMarkedRealization P generators rank b)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    TensorRealization.extendStructure Γ(X, U.1) Γ(X, V.1)
        (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
      (schemeMarkedAffineSections P generators rank A V).val.realization.obj := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  let C := (schemeRealizationToQuasiCoherent P rank b).obj A.obj.realization
  exact schemeStructurePullbackSectionsIso (𝟙 X) C U V inside ≪≫
    (sectionsStructureFunctor V.1).mapIso
      ((ObjectProperty.ι (fun C : SchemeTensorStructure X sig =>
        ∀ s, IsQuasiCoherentModule (C.carrier s))).mapIso
          ((schemeStructurePullbackId X).app C))

/-- On unit tensors the affine restriction comparison is precisely the
original carrier sheaf restriction, fixing its natural normalization. -/
theorem schemeMarkedAffineSectionsRestrictionIso_unit
    (A : SchemeMarkedRealization P generators rank b)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) (s : sig.SortType)
    (x : (A.obj.realization.obj.carrier s).val.obj (op U.1)) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside).hom.onSort s
      ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x) =
        (A.obj.realization.obj.carrier s).presheaf.map (homOfLE inside).op x := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  change ((Scheme.Modules.pullbackId X).hom.app (A.obj.realization.obj.carrier s)).val.app
    (op V.1) (affinePullbackSectionsEquiv (𝟙 X) (A.obj.realization.obj.carrier s)
      (A.obj.realization.property.1 s).1.quasiCoherent U V inside
      ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x)) = _
  rw [affinePullbackSectionsEquiv_unit]
  exact affinePullbackSectionsMap_id _ U V inside x

/-- The actual affine marking commutes with the original sheaf restriction
and the coordinatewise restriction of its named free coefficients. -/
theorem schemeMarkedAffineSections_marking_restrict
    (A : SchemeMarkedRealization P generators rank b)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) (s : sig.SortType)
    (x : Fin (generators s) → Γ(X, U.1)) :
    (A.obj.realization.obj.carrier s).presheaf.map (homOfLE inside).op
      ((schemeMarkedAffineSections P generators rank A U).val.marking s x) =
      (schemeMarkedAffineSections P generators rank A V).val.marking s
        (fun a => X.presheaf.map (homOfLE inside).op (x a)) := by
  change (A.obj.realization.obj.carrier s).presheaf.map (homOfLE inside).op
    ((A.obj.marking s).val.app (op U.1)
      ((freeModuleSheafSectionsEquiv X U.1 (generators s)).symm x)) =
    (A.obj.marking s).val.app (op V.1)
      ((freeModuleSheafSectionsEquiv X V.1 (generators s)).symm _)
  rw [freeModuleSheafSectionsEquiv_symm_restrict]
  exact congrArg (fun m => m ((freeModuleSheafSectionsEquiv X U.1 (generators s)).symm x))
    ((A.obj.marking s).val.naturality (homOfLE inside).op).symm

/-- The affine restriction comparison takes every original marked unit
tensor to the original restricted marking, retaining named coefficients. -/
theorem schemeMarkedAffineSectionsRestrictionIso_marking_unit
    (A : SchemeMarkedRealization P generators rank b)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) (s : sig.SortType)
    (x : Fin (generators s) → Γ(X, U.1)) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside).hom.onSort s
      ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)]
        ((schemeMarkedAffineSections P generators rank A U).val.marking s x)) =
      (schemeMarkedAffineSections P generators rank A V).val.marking s
        (fun a => X.presheaf.map (homOfLE inside).op (x a)) := by
  rw [schemeMarkedAffineSectionsRestrictionIso_unit]
  exact schemeMarkedAffineSections_marking_restrict P generators rank A U V inside s x

/-- The full linear marking square commutes with the canonical finite
free scalar-extension equivalence for an arbitrary affine inclusion. -/
theorem schemeMarkedAffineSectionsRestrictionIso_marking
    (A : SchemeMarkedRealization P generators rank b)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) (s : sig.SortType) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    ((schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside).hom.onSort s).comp
      (((schemeMarkedAffineSections P generators rank A U).val.marking s).baseChange Γ(X, V.1)) =
      ((schemeMarkedAffineSections P generators rank A V).val.marking s).comp
        (TensorProduct.piScalarRight Γ(X, U.1) Γ(X, V.1) Γ(X, V.1)
          (Fin (generators s))).toLinearMap := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  let g := ((schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside).hom.onSort s).comp
    (((schemeMarkedAffineSections P generators rank A U).val.marking s).baseChange Γ(X, V.1))
  let h := ((schemeMarkedAffineSections P generators rank A V).val.marking s).comp
    (TensorProduct.piScalarRight Γ(X, U.1) Γ(X, V.1) Γ(X, V.1)
      (Fin (generators s))).toLinearMap
  have unit : ∀ x, g ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x) =
      h ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x) := by
    intro x
    simpa only [g, h, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_coe, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_one] using
      schemeMarkedAffineSectionsRestrictionIso_marking_unit P generators rank A U V inside s x
  change g = h
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r x =>
    have hr : r ⊗ₜ[Γ(X, U.1)] x = r • ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, unit]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Each original named marking column restricts to that same named
column. In particular this applies to every selected chart column. -/
theorem schemeMarkedAffineSectionsRestrictionIso_column
    (A : SchemeMarkedRealization P generators rank b)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) (s : sig.SortType)
    (a : Fin (generators s)) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside).hom.onSort s
      ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)]
        ((schemeMarkedAffineSections P generators rank A U).val.marking s (Pi.single a 1))) =
      (schemeMarkedAffineSections P generators rank A V).val.marking s (Pi.single a 1) := by
  classical
  have coordinates : (fun j => X.presheaf.map (homOfLE inside).op
      ((Pi.single a 1 : Fin (generators s) → Γ(X, U.1)) j)) =
      (Pi.single a 1 : Fin (generators s) → Γ(X, V.1)) := by
    funext j
    by_cases hj : a = j
    · subst j
      simp only [Pi.single_eq_same, map_one]
    · simp only [Pi.single_eq_of_ne (Ne.symm hj), map_zero]
  have unit := schemeMarkedAffineSectionsRestrictionIso_marking_unit P generators rank A U V inside s
    (Pi.single a 1)
  rw [coordinates] at unit
  exact unit

/-- The affine scalar-extension comparison is natural in the original
marked realization maps. This equality uses their actual section maps. -/
theorem schemeMarkedAffineSectionsRestrictionIso_naturality
    {A B : SchemeMarkedRealization P generators rank b} (m : A ⟶ B)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) (s : sig.SortType) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (((m.hom.realization.hom.onSort s).val.app (op V.1)).hom).comp
        ((schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside).hom.onSort s) =
      ((schemeMarkedAffineSectionsRestrictionIso P generators rank B U V inside).hom.onSort s).comp
        ((((m.hom.realization.hom.onSort s).val.app (op U.1)).hom).baseChange Γ(X, V.1)) := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r x =>
    have unit :
        (m.hom.realization.hom.onSort s).val.app (op V.1)
          ((schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside).hom.onSort s
            ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x)) =
        (schemeMarkedAffineSectionsRestrictionIso P generators rank B U V inside).hom.onSort s
          ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)]
            ((m.hom.realization.hom.onSort s).val.app (op U.1) x)) := by
      rw [schemeMarkedAffineSectionsRestrictionIso_unit,
        schemeMarkedAffineSectionsRestrictionIso_unit]
      exact congrArg (fun q => q x)
        ((m.hom.realization.hom.onSort s).val.naturality (homOfLE inside).op)
    have hr : r ⊗ₜ[Γ(X, U.1)] x = r • ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul]
    exact congrArg (fun y => r • y) (by
      simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul] using unit)
  | add x y hx hy => simp only [map_add, hx, hy]

end
end SHIGURE.RealizationFamilies.Marked
