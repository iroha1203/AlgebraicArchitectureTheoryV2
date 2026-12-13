import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeEvaluation

/-! # Functorial maps of the actual symmetric degree sheaves -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X : Scheme.{u}} {M N P : X.Modules}

/-- Sectionwise intrinsic degrees retain the given module morphism. -/
def symmetricDegreePresheafMap (f : M ⟶ N) (n : ℕ) :
    symmetricDegreePresheaf M n ⟶ symmetricDegreePresheaf N n where
  app U := ModuleCat.ofHom
    (X := (symmetricDegreePresheaf M n).obj U)
    (Y := (symmetricDegreePresheaf N n).obj U)
    (degreePieceMap (R := X.presheaf.obj U) (f.val.app U).hom n)
  naturality {U V} i := by
    ext x
    apply Subtype.ext
    have h :
        (SHIGURE.symmetricMap (R := X.presheaf.obj V) (M.val.obj V) (f.val.app V).hom).toRingHom.comp
            ((SymmetricAlgebraSheaf.presheaf M).map i).hom =
          ((SymmetricAlgebraSheaf.presheaf N).map i).hom.comp
            (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom).toRingHom := by
      apply SymmetricAlgebraSheaf.ringHom_ext
      · intro r
        change SHIGURE.symmetricMap (R := X.presheaf.obj V) (M.val.obj V) (f.val.app V).hom
            ((SymmetricAlgebraSheaf.presheaf M).map i (algebraMap (X.presheaf.obj U) (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r)) =
          (SymmetricAlgebraSheaf.presheaf N).map i
            (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom
              (algebraMap (X.presheaf.obj U) (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r))
        rw [SymmetricAlgebraSheaf.presheaf_map_algebraMap, AlgHom.commutes,
          AlgHom.commutes, SymmetricAlgebraSheaf.presheaf_map_algebraMap]
      · intro m
        change SHIGURE.symmetricMap (R := X.presheaf.obj V) (M.val.obj V) (f.val.app V).hom
            ((SymmetricAlgebraSheaf.presheaf M).map i (SymmetricAlgebra.ι _ _ m)) =
          (SymmetricAlgebraSheaf.presheaf N).map i
            (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom
              (SymmetricAlgebra.ι _ _ m))
        rw [SymmetricAlgebraSheaf.presheaf_map_ι]
        change SHIGURE.symmetricMap (R := X.presheaf.obj V) (M.val.obj V) (f.val.app V).hom
            (SymmetricAlgebra.ι (X.presheaf.obj V) (M.val.obj V) (M.val.map i m)) =
          (SymmetricAlgebraSheaf.presheaf N).map i
            (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom
              (SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) m))
        rw [SHIGURE.symmetricMap_ι, SHIGURE.symmetricMap_ι, SymmetricAlgebraSheaf.presheaf_map_ι]
        exact congrArg (SymmetricAlgebra.ι _ _)
          (PresheafOfModules.naturality_apply f.val i m)
    exact congrArg (fun g => g x.val) h

/-- The sectionwise degree construction preserves the identity on arbitrary modules; the
normal form is the presheaf identity.
-/
@[simp] theorem symmetricDegreePresheafMap_id (M : X.Modules) (n : ℕ) :
    symmetricDegreePresheafMap (𝟙 M) n = 𝟙 _ := by
  ext U x
  exact LinearMap.congr_fun (degreePieceMap_id (R := X.presheaf.obj U) (M := M.val.obj U) n) x

/-- The sectionwise degree construction preserves composition. This normal form supplies
the actual presheaf functor law before sheafification.
-/
theorem symmetricDegreePresheafMap_comp (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    symmetricDegreePresheafMap (f ≫ g) n =
      symmetricDegreePresheafMap f n ≫ symmetricDegreePresheafMap g n := by
  ext U x
  exact LinearMap.congr_fun (degreePieceMap_comp (R := X.presheaf.obj U) (f.val.app U).hom (g.val.app U).hom n) x

/-- Computing the adjunction on a section shows how to check a degree sheaf map on presheaf inputs
in Proposition 7.9(4). -/
private theorem degreeSheafHomEquiv_apply (M : X.Modules) (n : ℕ) (T : X.Modules)
    (g : symmetricDegreeSheaf M n ⟶ T) (U : X.Opensᵒᵖ)
    (x : (symmetricDegreePresheaf M n).obj U) :
    (symmetricDegreeSheafHomEquiv M n T g).app U x =
      g.val.app U ((symmetricDegreeSheafUnit M n).app U x) := rfl

/-- The actual sheaf map extends the given degree map by module sheafification. -/
def symmetricDegreeSheafMap (f : M ⟶ N) (n : ℕ) :
    symmetricDegreeSheaf M n ⟶ symmetricDegreeSheaf N n :=
  (symmetricDegreeSheafHomEquiv M n _).symm
    (symmetricDegreePresheafMap f n ≫ symmetricDegreeSheafUnit N n)

/-- The entire sectionwise degree map, not just pure products, survives sheafification. -/
theorem symmetricDegreeSheafMap_unit (f : M ⟶ N) (n : ℕ) (U : X.Opensᵒᵖ)
    (x : (symmetricDegreePresheaf M n).obj U) :
    (symmetricDegreeSheafMap f n).val.app U ((symmetricDegreeSheafUnit M n).app U x) =
      (symmetricDegreeSheafUnit N n).app U ((symmetricDegreePresheafMap f n).app U x) := by
  have h := (symmetricDegreeSheafHomEquiv M n (symmetricDegreeSheaf N n)).apply_symm_apply
    (symmetricDegreePresheafMap f n ≫ symmetricDegreeSheafUnit N n)
  exact (degreeSheafHomEquiv_apply M n _ (symmetricDegreeSheafMap f n) U x).symm.trans
    (congrArg (fun g => g.app U x) h)

/-- The sheafified degree construction preserves identity by its universal property. The
normal form is the actual module-sheaf identity.
-/
@[simp] theorem symmetricDegreeSheafMap_id (M : X.Modules) (n : ℕ) :
    symmetricDegreeSheafMap (𝟙 M) n = 𝟙 _ := by
  apply (symmetricDegreeSheafHomEquiv M n _).injective
  ext U x
  change (symmetricDegreeSheafMap (𝟙 M) n).val.app U
      ((symmetricDegreeSheafUnit M n).app U x) = (symmetricDegreeSheafUnit M n).app U x
  rw [symmetricDegreeSheafMap_unit, symmetricDegreePresheafMap_id]
  rfl

/-- The sheafified degree construction preserves composition on all modules. This normal
form supports basis-independent degree functoriality.
-/
theorem symmetricDegreeSheafMap_comp (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    symmetricDegreeSheafMap (f ≫ g) n = symmetricDegreeSheafMap f n ≫ symmetricDegreeSheafMap g n := by
  apply (symmetricDegreeSheafHomEquiv M n _).injective
  ext U x
  change (symmetricDegreeSheafMap (f ≫ g) n).val.app U ((symmetricDegreeSheafUnit M n).app U x) =
    (symmetricDegreeSheafMap g n).val.app U
      ((symmetricDegreeSheafMap f n).val.app U ((symmetricDegreeSheafUnit M n).app U x))
  rw [symmetricDegreeSheafMap_unit, symmetricDegreeSheafMap_unit, symmetricDegreeSheafMap_unit,
    symmetricDegreePresheafMap_comp]
  rfl

/-- Every actual module morphism acts functorially on the degree sheaf. -/
def symmetricDegreeSheafFunctor (X : Scheme.{u}) (n : ℕ) : X.Modules ⥤ X.Modules where
  obj M := symmetricDegreeSheaf M n
  map f := symmetricDegreeSheafMap f n
  map_id M := symmetricDegreeSheafMap_id M n
  map_comp f g := symmetricDegreeSheafMap_comp f g n

/-- The canonical inclusion is computed on every original degree section. -/
theorem symmetricDegreeInclusion_unit (M : X.Modules) (n : ℕ) (U : X.Opensᵒᵖ)
    (x : (symmetricDegreePresheaf M n).obj U) :
    (symmetricDegreeInclusion M n).val.app U ((symmetricDegreeSheafUnit M n).app U x) =
      (toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf M)).app U x.val := by
  exact (degreeSheafHomEquiv_apply M n _ (symmetricDegreeInclusion M n) U x).symm.trans
    (congrArg (fun g => g.app U x) (symmetricDegreeInclusion_restrict M n))

/-- For a given module morphism, compare the algebra map on unit sections with the sectionwise
symmetric map in Proposition 7.9(4). -/
private theorem symmetricAlgebraSheafMap_unit (f : M ⟶ N) (U : X.Opensᵒᵖ)
    (x : SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) :
    (SymmetricAlgebraSheaf.map f).right.val.app U
        ((toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf M)).app U x) =
      (toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf N)).app U
        (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom x) := by
  have h :
      ((SymmetricAlgebraSheaf.map f).right.val.app U).hom.comp
          ((toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf M)).app U).hom =
        ((toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf N)).app U).hom.comp
          (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom).toRingHom := by
    apply SymmetricAlgebraSheaf.ringHom_ext
    · intro r
      change (SymmetricAlgebraSheaf.map f).right.val.app U
          ((toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf M)).app U
            (algebraMap (X.presheaf.obj U) (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r)) =
        (toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf N)).app U
          (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom
            (algebraMap (X.presheaf.obj U) (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r))
      rw [AlgHom.commutes]
      change (SymmetricAlgebraSheaf.map f).right.val.app U
          ((SymmetricAlgebraSheaf.algebra M).hom.val.app U r) =
        (SymmetricAlgebraSheaf.algebra N).hom.val.app U r
      exact (congrArg (fun g => g.val.app U r) (SymmetricAlgebraSheaf.map f).w).symm
    · intro m
      change (SymmetricAlgebraSheaf.map f).right.val.app U
          ((toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf M)).app U
            (SymmetricAlgebra.ι _ _ m)) =
        (toSheafify (Opens.grothendieckTopology X) (SymmetricAlgebraSheaf.presheaf N)).app U
          (SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom
            (SymmetricAlgebra.ι _ _ m))
      rw [SHIGURE.symmetricMap_ι]
      change (SymmetricAlgebraSheaf.map f).right.val.app U ((SymmetricAlgebraSheaf.ι M).val.app U m) =
        (SymmetricAlgebraSheaf.ι N).val.app U (f.val.app U m)
      exact SymmetricAlgebraSheaf.map_ι_apply f U m
  exact congrArg (fun g => g x) h

/-- The degree map is the restriction of the existing actual symmetric-algebra map. -/
theorem symmetricDegreeSheafMap_inclusion (f : M ⟶ N) (n : ℕ) :
    symmetricDegreeSheafMap f n ≫ symmetricDegreeInclusion N n =
      symmetricDegreeInclusion M n ≫ (algebraUnderlyingFunctor X).map (SymmetricAlgebraSheaf.map f) := by
  apply (symmetricDegreeSheafHomEquiv M n _).injective
  ext U x
  change (symmetricDegreeInclusion N n).val.app U
      ((symmetricDegreeSheafMap f n).val.app U ((symmetricDegreeSheafUnit M n).app U x)) =
    (SymmetricAlgebraSheaf.map f).right.val.app U
      ((symmetricDegreeInclusion M n).val.app U ((symmetricDegreeSheafUnit M n).app U x))
  rw [symmetricDegreeSheafMap_unit, symmetricDegreeInclusion_unit,
    symmetricDegreeInclusion_unit, symmetricAlgebraSheafMap_unit]
  rfl

/-- Pure degree sections keep every original factor under a module morphism. -/
theorem symmetricDegreeSheafMap_pure (f : M ⟶ N) (n : ℕ) (U : X.Opensᵒᵖ)
    (x : ULift.{u} (Fin n) → M.val.obj U) :
    (symmetricDegreeSheafMap f n).val.app U (symmetricDegreePure M n U x) =
      symmetricDegreePure N n U (fun i => f.val.app U (x i)) := by
  rw [symmetricDegreePure, symmetricDegreeSheafMap_unit, symmetricDegreePure]
  apply congrArg ((symmetricDegreeSheafUnit N n).app U)
  apply Subtype.ext
  change SHIGURE.symmetricMap (R := X.presheaf.obj U) (M.val.obj U) (f.val.app U).hom
      (∏ i, SymmetricAlgebra.ι _ _ (x i)) =
    ∏ i, SymmetricAlgebra.ι _ _ (f.val.app U (x i))
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => SHIGURE.symmetricMap_ι (R := X.presheaf.obj U) _ _ (x i))

/-- Pure original degree sections determine every morphism out of the actual degree sheaf. -/
theorem symmetricDegreeSheaf_hom_ext_pure (M : X.Modules) (n : ℕ) {T : X.Modules}
    {a b : symmetricDegreeSheaf M n ⟶ T}
    (h : ∀ (U : X.Opensᵒᵖ) (x : ULift.{u} (Fin n) → M.val.obj U),
      a.val.app U (symmetricDegreePure M n U x) =
        b.val.app U (symmetricDegreePure M n U x)) : a = b := by
  apply (symmetricDegreeSheafHomEquiv M n T).injective
  ext U q
  obtain ⟨t, rfl⟩ := symPowerToDegreePiece_surjective (R := X.presheaf.obj U) (M := M.val.obj U) n q
  have e :
      (((a.val.app U).hom.comp ((symmetricDegreeSheafUnit M n).app U).hom).comp
        (symPowerToDegreePiece (R := X.presheaf.obj U) (M := M.val.obj U) n)) =
      (((b.val.app U).hom.comp ((symmetricDegreeSheafUnit M n).app U).hom).comp
        (symPowerToDegreePiece (R := X.presheaf.obj U) (M := M.val.obj U) n)) := by
    apply symPowerLinearMap_ext
    intro x
    have hp : symPowerToDegreePiece (R := X.presheaf.obj U) (M := M.val.obj U) n
        (SymmetricPower.tprod (X.presheaf.obj U) x) =
        (⟨∏ i, SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) (x i),
          ⟨SymmetricPower.tprod _ x, symPowerToAlgebra_tprod _ _ n x⟩⟩ :
          (symmetricDegreePresheaf M n).obj U) := by
      apply Subtype.ext
      exact symPowerToAlgebra_tprod _ _ n x
    change a.val.app U ((symmetricDegreeSheafUnit M n).app U
        (symPowerToDegreePiece n (SymmetricPower.tprod _ x))) =
      b.val.app U ((symmetricDegreeSheafUnit M n).app U
        (symPowerToDegreePiece n (SymmetricPower.tprod _ x)))
    rw [hp]
    exact h U x
  exact LinearMap.congr_fun e t

end SHIGURE.PolynomialRealizations
