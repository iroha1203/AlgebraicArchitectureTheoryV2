import Formal.SHIGURE.Part2.StackQuantities.SplitFreeModuleAffineLabels

/-! # Affine coefficients of locally constant free-module sections -/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
universe u

/-- Multiplying an idempotent label row by its coefficient at one label leaves only the basis
vector for that label, scaled by that coefficient. -/
private theorem labelCoefficients_smul (R : CommRingCat.{u}) {X : Type u}
    (l : LocallyConstant (Spec R) X) (x : X) :
    Copying.labelCoefficients l x • Copying.labelCoefficients l =
      Copying.labelCoefficients l x • Finsupp.single x (1 : R) := by
  classical
  have h := Copying.isCopyRow_labelCoefficients l
  apply Finsupp.ext
  intro y
  by_cases hy : x = y
  · subst y
    simpa only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      using h.1 x
  · simpa only [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hy), smul_eq_mul,
      mul_zero] using h.2.1 hy

/-- Equality after multiplication by a scalar becomes equality of restrictions on its basic open,
where that scalar acts invertibly. -/
private theorem restrict_eq_of_smul_eq (R : CommRingCat.{u}) (M : (Spec R).Modules)
    (r : R) (s t : moduleSpecΓFunctor.obj M) (h : r • s = r • t) :
    (modulesSpecToSheaf.obj M).presheaf.map
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op s =
      (modulesSpecToSheaf.obj M).presheaf.map
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op t := by
  have hr := congrArg ((modulesSpecToSheaf.obj M).presheaf.map
    (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op) h
  simp only [map_smul] at hr
  exact ((Module.End.isUnit_iff _).mp (tilde.isUnit_algebraMap_end_basicOpen M r)).1 hr

/-- The inverse module isomorphism commutes with scalar multiplication by linearity. -/
private theorem moduleIso_inv_smul {R : Type*} [CommRing R] {M N : ModuleCat R}
    (e : M ≅ N) (r : R) (z : N) : e.inv (r • z) = r • e.inv z :=
  e.inv.hom.map_smul r z

/-- On the basic open of a label coefficient, the section represented by the idempotent
coefficient row restricts to that label's named free section. -/
private theorem spec_coefficients_restrict (R : CommRingCat.{u}) {X : Type u}
    (l : LocallyConstant (Spec R) X) (x : X) :
    let V := PrimeSpectrum.basicOpen (Copying.labelCoefficients l x)
    (splitFreeModule (Spec R) X).val.map (homOfLE (show V ≤ ⊤ from le_top)).op
        ((splitFreeModuleSpecSections R X).inv (Copying.labelCoefficients l)) =
      (SheafOfModules.freeSection (R := (Spec R).ringCatSheaf) x).val (op V) := by
  dsimp only
  have h := congrArg (fun z => (splitFreeModuleSpecSections R X).inv z)
    (labelCoefficients_smul R l x)
  dsimp only at h
  rw [moduleIso_inv_smul, moduleIso_inv_smul, splitFreeModuleSpecSections_inv_single] at h
  have hr := restrict_eq_of_smul_eq R (splitFreeModule (Spec R) X)
    (Copying.labelCoefficients l x) _ _ h
  exact hr.trans (PresheafOfModules.sections_property
    (SheafOfModules.freeSection (R := (Spec R).ringCatSheaf) x)
    (homOfLE (show PrimeSpectrum.basicOpen (Copying.labelCoefficients l x) ≤ ⊤ from le_top)).op)

/-- On a spectrum, the actual glued basis section has the idempotent coefficients
of its locally constant label. The label set can be infinite. -/
theorem splitFreeModuleSpecSections_inv_labelCoefficients (R : CommRingCat.{u}) {X : Type u}
    (l : LocallyConstant (Spec R) X) :
    (splitFreeModuleSpecSections R X).inv (Copying.labelCoefficients l) =
      (locallyConstantModuleSection (splitFreeModule (Spec R) X) l
        (fun x => SheafOfModules.freeSection (R := (Spec R).ringCatSheaf) x)).val (op ⊤) := by
  apply TopCat.Presheaf.IsSheaf.section_ext (modulesSpecToSheaf.obj (splitFreeModule (Spec R) X)).2
  intro p _
  let V := PrimeSpectrum.basicOpen (Copying.labelCoefficients l (l p))
  have hV : ∀ q ∈ V, l q = l p := fun q hq =>
    (Copying.mem_basicOpen_labelIdempotent l (l p) q).mp hq
  refine ⟨V, le_top, (Copying.mem_basicOpen_labelIdempotent l (l p) p).mpr rfl, ?_⟩
  exact (spec_coefficients_restrict R l (l p)).trans
    ((locallyConstantModuleSection_on (splitFreeModule (Spec R) X) l _ V (l p) hV).symm.trans
      (PresheafOfModules.sections_property _ (homOfLE (show V ≤ ⊤ from le_top)).op).symm)

/-- An equality under the forward module-sheaf comparison determines the inverse image of the
target section on the same open. -/
private theorem moduleIso_inv_app_eq {T : Scheme.{u}} {M N : T.Modules}
    (e : M ≅ N) (U : T.Opens) (x : M.val.obj (op U)) (y : N.val.obj (op U))
    (h : e.hom.val.app (op U) x = y) : e.inv.val.app (op U) y = x := by
  rw [← h]
  exact congrArg (fun m : M ⟶ M => m.val.app (op U) x) e.hom_inv_id

/-- Four prescribed evaluations determine the value of their four-function composite in the stated
order. -/
private theorem point_chain_four {A B C D E : Type*}
    (f : A → B) (g : B → C) (h : C → D) (k : D → E)
    (a : A) (b : B) (c : C) (d : D) (e : E)
    (hf : f a = b) (hg : g b = c) (hh : h c = d) (hk : k d = e) :
    k (h (g (f a))) = e := by rw [hf, hg, hh, hk]

/-- Affine coefficients of the actual section glued along a locally constant label
are the idempotents of the label fibres pulled back to the affine spectrum. -/
theorem splitFreeModuleAffineSections_inv_labelCoefficients (T : Scheme.{u}) {X : Type u}
    (U : T.affineOpens) (l : LocallyConstant T X) :
    (splitFreeModuleAffineSections T X U).inv
        (Copying.labelCoefficients (l.comap ⟨U.property.fromSpec, U.property.fromSpec.continuous⟩)) =
      (locallyConstantModuleSection (splitFreeModule T X) l
        (fun x => SheafOfModules.freeSection (R := T.ringCatSheaf) x)).val (op U.1) := by
  let f := U.property.fromSpec
  let M := splitFreeModule T X
  let s := locallyConstantModuleSection M l
    (fun x => SheafOfModules.freeSection (R := T.ringCatSheaf) x)
  have h₁ := splitFreeModuleSpecSections_inv_labelCoefficients Γ(T, U.1)
    (l.comap ⟨f, f.continuous⟩)
  have pulled := congrArg (fun t : (splitFreeModule (Spec Γ(T, U.1)) X).sections => t.val (op ⊤))
    (splitFreeModulePullbackIso_locallyConstant f l)
  have h₂ := moduleIso_inv_app_eq (splitFreeModulePullbackIso f X) ⊤
    ((modulePullbackSection f M s).val (op ⊤))
    ((locallyConstantModuleSection (splitFreeModule (Spec Γ(T, U.1)) X)
      (l.comap ⟨f, f.continuous⟩)
      (fun x => SheafOfModules.freeSection (R := (Spec Γ(T, U.1)).ringCatSheaf) x)).val (op ⊤)) pulled
  have h₃ := restrictPullbackIso_inv_section_top f M s
  have h₄ := (affineModuleSectionsIso_restrict_unit U.property M (s.val (op ⊤))).trans
    (PresheafOfModules.sections_property s (homOfLE (show U.1 ≤ ⊤ from le_top)).op)
  rw [splitFreeModuleAffineSections_inv_apply]
  exact point_chain_four _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄

/-- Applying the forward module isomorphism to the inverse image of a target element recovers that
element. -/
private theorem moduleIso_hom_inv_apply {R : Type*} [Ring R] {M N : ModuleCat R}
    (e : M ≅ N) (y : N) : e.hom (e.inv y) = y :=
  congrArg (fun m : N ⟶ N => m y) e.inv_hom_id

/-- The affine section comparison reads a locally constant family of named
basis sections as its actual finitely supported idempotent coefficient row. -/
theorem splitFreeModuleAffineSections_locallyConstant (T : Scheme.{u}) {X : Type u}
    (U : T.affineOpens) (l : LocallyConstant T X) :
    (splitFreeModuleAffineSections T X U).hom
        ((locallyConstantModuleSection (splitFreeModule T X) l
          (fun x => SheafOfModules.freeSection (R := T.ringCatSheaf) x)).val (op U.1)) =
      Copying.labelCoefficients (l.comap ⟨U.property.fromSpec, U.property.fromSpec.continuous⟩) := by
  have h := congrArg (fun z => (splitFreeModuleAffineSections T X U).hom z)
    (splitFreeModuleAffineSections_inv_labelCoefficients T U l)
  exact h.symm.trans (moduleIso_hom_inv_apply (splitFreeModuleAffineSections T X U) _)

end SHIGURE.StackQuantities
