import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientAffineEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricFreeNaturalMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientAffineSections
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates
import Formal.SHIGURE.Part2.Schemes.AffineRestrictionSections
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientEvaluation

/-! # Intrinsic coefficients and independent sheaf natural families

Actual global symmetric coefficient sections classify independently given
natural maps on every test scheme. The inverse extracts coefficients on
free affine charts from all-algebra generic inputs, proves their restriction
compatibility, and glues them using the original sheaf condition. Actual
pullback comparisons make coefficient evaluation natural; its generic
readout supplies the independently defined degree bound.
-/

universe u v w
noncomputable section
namespace SHIGURE.PolynomialRealizations

open scoped TensorProduct

section SheafCharts

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TopologicalSpace

variable {X : Scheme.{u}}

/-- Restrict an actual affine basis using the existing quasi-coherent affine section comparison. -/
private def affineBasisRestrict (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U V : X.affineOpens) (inside : V.1 ≤ U.1) {ι : Type u}
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1))) :
    Module.Basis ι Γ(X, V.1) (E.val.obj (op V.1)) := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  exact (b.baseChange Γ(X, V.1)).map (affineRestrictionSectionsEquiv E qc U V inside)

/-- Finite local freeness gives a common free affine neighborhood inside every prescribed open. -/
private theorem exists_common_affine_bases (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (W : X.Opens) (x : X) (hx : x ∈ W) :
    ∃ U : X.affineOpens, U.1 ≤ W ∧ x ∈ U.1 ∧ ∃ m n : ℕ,
      Nonempty (Module.Basis (ULift.{u} (Fin m)) Γ(X, U.1) (E.val.obj (op U.1))) ∧
      Nonempty (Module.Basis (ULift.{u} (Fin n)) Γ(X, U.1) (F.val.obj (op U.1))) := by
  obtain ⟨U, m, hxU, ⟨bE⟩⟩ := MinimalScheme.exists_affineCoefficientBasis E hE x
  obtain ⟨V, n, hxV, ⟨bF⟩⟩ := MinimalScheme.exists_affineCoefficientBasis F hF x
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, inside⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (U.1 ⊓ V.1) ⊓ W from ⟨⟨hxU, hxV⟩, hx⟩) ((U.1 ⊓ V.1) ⊓ W).isOpen
  refine ⟨⟨A, hA⟩, inside.trans inf_le_right, hxA, m, n, ?_, ?_⟩
  · exact ⟨affineBasisRestrict E hE.quasiCoherent U ⟨A, hA⟩
      (inside.trans (inf_le_left.trans inf_le_left)) (bE.reindex Equiv.ulift.symm)⟩
  · exact ⟨affineBasisRestrict F hF.quasiCoherent V ⟨A, hA⟩
      (inside.trans (inf_le_left.trans inf_le_right)) (bF.reindex Equiv.ulift.symm)⟩

/-- A small cover index recording actual free affine charts and their two finite bases. -/
private abbrev FreeAffineCharts (E F : X.Modules) :=
  Σ U : X.affineOpens, Σ m : ℕ, Σ n : ℕ,
    Module.Basis (ULift.{u} (Fin m)) Γ(X, U.1) (E.val.obj (op U.1)) ×
      Module.Basis (ULift.{u} (Fin n)) Γ(X, U.1) (F.val.obj (op U.1))

/-- The actual common free affine charts cover the whole original scheme. -/
private theorem freeAffineCharts_cover (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) :
    (⨆ i : FreeAffineCharts E F, i.1.1) = (⊤ : X.Opens) := by
  apply top_le_iff.mp
  intro x _
  obtain ⟨U, _, hx, m, n, ⟨bE⟩, ⟨bF⟩⟩ :=
    exists_common_affine_bases E F hE hF ⊤ x (Set.mem_univ x)
  exact Opens.mem_iSup.mpr ⟨⟨U, m, n, bE, bF⟩, hx⟩

/-- Glue actual compatible module sections using the original sheaf unique-gluing theorem. -/
private def moduleCoverGlue (C : X.Modules) {I : Type u}
    (U : I → X.Opens) (W : X.Opens) (covers : (⨆ i, U i) = W)
    (s : ∀ i, C.val.obj (op (U i)))
    (compatible : TopCat.Presheaf.IsCompatible C.presheaf U s) : C.val.obj (op W) := by
  subst W
  exact Classical.choose (C.isSheaf.isSheafUniqueGluing U s compatible)

/-- The actual glued section restricts to each original section of the compatible family. -/
private theorem moduleCoverGlue_restrict (C : X.Modules) {I : Type u}
    (U : I → X.Opens) (W : X.Opens) (covers : (⨆ i, U i) = W)
    (s : ∀ i, C.val.obj (op (U i)))
    (compatible : TopCat.Presheaf.IsCompatible C.presheaf U s) (i : I) :
    C.val.map (homOfLE ((le_iSup U i).trans covers.le)).op
      (moduleCoverGlue C U W covers s compatible) = s i := by
  subst W
  exact (Classical.choose_spec (C.isSheaf.isSheafUniqueGluing U s compatible)).1 i

/-- The actual sheaf gluing is the unique section with the designated cover restrictions. -/
private theorem moduleCoverGlue_unique (C : X.Modules) {I : Type u}
    (U : I → X.Opens) (W : X.Opens) (covers : (⨆ i, U i) = W)
    (s : ∀ i, C.val.obj (op (U i)))
    (compatible : TopCat.Presheaf.IsCompatible C.presheaf U s) (c : C.val.obj (op W))
    (hc : ∀ i, C.val.map (homOfLE ((le_iSup U i).trans covers.le)).op c = s i) :
    c = moduleCoverGlue C U W covers s compatible := by
  subst W
  have hc' : TopCat.Presheaf.IsGluing C.presheaf U s c := by
    intro i
    exact hc i
  exact (Classical.choose_spec
    (C.isSheaf.isSheafUniqueGluing U (sf := s) (cpt := compatible))).2 c hc'

/-- Pulling back an actual section is independent of first restricting its source affine open. -/
private theorem affinePullbackSectionsMap_restrict {Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (U V : X.affineOpens) (W : Y.affineOpens)
    (inside : V.1 ≤ U.1) (hV : W.1 ≤ f ⁻¹ᵁ V.1) (hU : W.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    affinePullbackSectionsMap f M V W hV (M.val.map (homOfLE inside).op x) =
      affinePullbackSectionsMap f M U W hU x := by
  simp only [affinePullbackSectionsMap_apply]
  let P := (Scheme.Modules.pullback f).obj M
  have hn := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val (homOfLE inside).op x
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op V.1))
      (M.presheaf.map (homOfLE inside).op x) =
    P.presheaf.map (homOfLE (f.preimage_mono inside)).op
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) x) at hn
  have mapped := congrArg (fun y => P.presheaf.map (homOfLE hV).op y) hn
  have restrictions : P.presheaf.map (homOfLE (f.preimage_mono inside)).op ≫
      P.presheaf.map (homOfLE hV).op = P.presheaf.map (homOfLE hU).op := by
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg P.presheaf.map (Subsingleton.elim _ _)
  have hr := congrArg (fun k => k
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) x)) restrictions
  exact mapped.trans hr

/-- The actual structure-module morphism corresponding to an original top section. -/
private def topSectionUnitHom (M : X.Modules) (s : M.val.obj (op ⊤)) : unitModule X ⟶ M :=
  (M.unitHomEquiv.trans (moduleSectionsTopEquiv M)).symm s

/-- The structure-module morphism sends one to its original top section. -/
private theorem topSectionUnitHom_top (M : X.Modules) (s : M.val.obj (op ⊤)) :
    (topSectionUnitHom M s).val.app (op ⊤) (1 : Γ(X, ⊤)) = s :=
  (M.unitHomEquiv.trans (moduleSectionsTopEquiv M)).apply_symm_apply s

/-- Postcomposition of an actual structure-module morphism acts on its native top section. -/
private theorem topSection_postcomp {T : Scheme.{u}} {M N : T.Modules}
    (x : unitModule T ⟶ M) (a : M ⟶ N) :
    moduleSectionsTopEquiv N (N.unitHomEquiv (x ≫ a)) =
      a.val.app (op ⊤) (moduleSectionsTopEquiv M (M.unitHomEquiv x)) := rfl

/-- Pull an actual global coefficient section to a genuine coefficient
point on an arbitrary test scheme using the canonical coefficient comparison. -/
def symmetricCoefficientPointPullback (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    {T : Scheme.{u}} (g : T ⟶ X) :
    unitModule T ⟶ symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
      ((Scheme.Modules.pullback g).obj F) d :=
  (RealizationFamilies.unitModulePullbackIso g).inv ≫
    (Scheme.Modules.pullback g).map (topSectionUnitHom (symmetricCoefficientSheaf E F d) c) ≫
      (symmetricCoefficientPullbackIso g E F hE hF d).hom

/-- The pulled coefficient point has the original adjunction-unit top
section, followed by the actual coefficient pullback comparison. -/
theorem symmetricCoefficientPointPullback_top (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    {T : Scheme.{u}} (g : T ⟶ X) :
    moduleSectionsTopEquiv _ ((symmetricCoefficientSheaf
      ((Scheme.Modules.pullback g).obj E) ((Scheme.Modules.pullback g).obj F) d).unitHomEquiv
        (symmetricCoefficientPointPullback E F hE hF d c g)) =
      (symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
          (symmetricCoefficientSheaf E F d)).val.app (op ⊤) c) := by
  unfold symmetricCoefficientPointPullback
  rw [topSection_postcomp]
  change (symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤)
    (((RealizationFamilies.unitModulePullbackIso g).inv ≫ (Scheme.Modules.pullback g).map
      (topSectionUnitHom (symmetricCoefficientSheaf E F d) c)).val.app (op ⊤) (1 : Γ(T, ⊤))) = _
  rw [unitPointPullback_top, topSectionUnitHom_top]

/-- Actual global symmetric coefficients act on every actual test point.
The natural-family structure is supplied by the pullback coherence proof. -/
def symmetricCoefficientSectionApp (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    (T : Scheme.{u}) (g : T ⟶ X) (x : ModulePoint E g) : ModulePoint F g :=
  coefficientEvaluateAtPoint ((Scheme.Modules.pullback g).obj E) ((Scheme.Modules.pullback g).obj F) d
    (symmetricCoefficientPointPullback E F hE hF d c g) x

/-- Equality after affine pullback gives equality on the original affine component. -/
private theorem moduleHom_affine_component {T : Scheme.{u}} {P Q : T.Modules}
    (a b : P ⟶ Q) (V : T.affineOpens)
    (h : (Scheme.Modules.pullback V.property.fromSpec).map a =
      (Scheme.Modules.pullback V.property.fromSpec).map b) :
    a.val.app (op V.1) = b.val.app (op V.1) := by
  apply (cancel_epi (affineModuleSectionsIso V.property P).hom).mp
  rw [← affineModuleSectionsIso_naturality, ← affineModuleSectionsIso_naturality]
  congr 1
  have hr : (Scheme.Modules.restrictFunctor V.property.fromSpec).map a =
      (Scheme.Modules.restrictFunctor V.property.fromSpec).map b := by
    apply (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback V.property.fromSpec).hom.app Q)).mp
    rw [(Scheme.Modules.restrictFunctorIsoPullback V.property.fromSpec).hom.naturality a,
      (Scheme.Modules.restrictFunctorIsoPullback V.property.fromSpec).hom.naturality b, h]
  exact congrArg (moduleSpecΓFunctor (R := Γ(T, V.1))).map hr

/-- Actual module points are equal when their affine pullbacks agree near every point. -/
private theorem modulePoint_eq_of_local_affine_pullbacks {T : Scheme.{u}} (g : T ⟶ X)
    (F : X.Modules) (a b : ModulePoint F g)
    (h : ∀ t : T, ∃ V : T.affineOpens, t ∈ V.1 ∧
      modulePointPullback g V.property.fromSpec F a =
        modulePointPullback g V.property.fromSpec F b) : a = b := by
  let P := (Scheme.Modules.pullback g).obj F
  apply (P.unitHomEquiv.trans (moduleSectionsTopEquiv P)).injective
  change (P.unitHomEquiv a).val (op ⊤) = (P.unitHomEquiv b).val (op ⊤)
  apply P.isSheaf.section_ext
  intro t _
  obtain ⟨V, ht, hp⟩ := h t
  refine ⟨V.1, le_top, ht, ?_⟩
  have hh : (Scheme.Modules.pullback V.property.fromSpec).map a =
      (Scheme.Modules.pullback V.property.fromSpec).map b := by
    apply (cancel_epi (RealizationFamilies.unitModulePullbackIso V.property.fromSpec).inv).mp
    apply (cancel_mono ((Scheme.Modules.pullbackComp V.property.fromSpec g).hom.app F)).mp
    simpa only [modulePointPullback, Category.assoc] using hp
  have hc := moduleHom_affine_component a b V hh
  have ha := (P.unitHomEquiv a).property (homOfLE (show V.1 ≤ ⊤ from le_top)).op
  have hb := (P.unitHomEquiv b).property (homOfLE (show V.1 ≤ ⊤ from le_top)).op
  exact ha.trans ((congrArg (fun f => f (1 : Γ(T, V.1))) hc).trans hb.symm)

/-- Transport actual natural-family values along equality of their original base morphisms. -/
private theorem naturalApps_eq_of_base_eq {E F : X.Modules} {T : Scheme.{u}}
    {g g' : T ⟶ X} (same : g = g') (a b : SheafNaturalMap E F)
    (h : ∀ x : ModulePoint E g, a.app T g x = b.app T g x) :
    ∀ x : ModulePoint E g', a.app T g' x = b.app T g' x := by
  cases same
  exact h

/-- Free affine chart algebra tests detect independent natural families
on every test scheme. Finite local freeness supplies a common chart near
every image point; actual sheaf separation recovers the nonaffine values. -/
theorem SheafNaturalMap.ext_free_affine_tests {E F : X.Modules}
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    {a b : SheafNaturalMap E F}
    (h : ∀ (U : X.affineOpens) (ι κ : Type u) [Finite ι] [Finite κ]
      (_bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
      (_bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1)))
      (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S]
      (x : ModulePoint E (sheafAffineAlgebraTest U S)),
      a.app (Spec (.of S)) (sheafAffineAlgebraTest U S) x =
        b.app (Spec (.of S)) (sheafAffineAlgebraTest U S) x) : a = b := by
  apply SheafNaturalMap.ext
  intro T g x
  apply modulePoint_eq_of_local_affine_pullbacks g F
  intro t
  obtain ⟨U, _, htU, m, n, ⟨bE⟩, ⟨bF⟩⟩ :=
    exists_common_affine_bases E F hE hF ⊤ (g t) (Set.mem_univ (g t))
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, inside⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open htU (g ⁻¹ᵁ U.1).isOpen
  refine ⟨⟨V, hV⟩, htV, ?_⟩
  rw [a.naturality, b.naturality]
  let S := Γ(T, V)
  letI : Algebra Γ(X, U.1) S := (g.appLE U.1 V inside).hom.toAlgebra
  have same : sheafAffineAlgebraTest U S = hV.fromSpec ≫ g := by
    exact IsAffineOpen.SpecMap_appLE_fromSpec g U.property hV inside
  exact naturalApps_eq_of_base_eq same a b
    (h U (ULift.{u} (Fin m)) (ULift.{u} (Fin n)) bE bF S)
    (modulePointPullback g hV.fromSpec E x)

/-- Recover an actual local coefficient section from an independent
bounded sheaf natural family by its generic input on this free affine chart. -/
def recoverSymmetricCoefficientAffine (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) :
    (symmetricCoefficientSheaf E F d).val.obj (op U.1) :=
  (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d).symm
    (sheafAffineBoundedNaturalMap η d hη hE.quasiCoherent hF.quasiCoherent U bE bF)

/-- Recovered actual coefficients have exactly the generic polynomial
readout of the original independent sheaf natural map. -/
theorem recoverSymmetricCoefficientAffine_generic (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (j : κ) :
    (symmetricCoefficientBasisPolynomialEquiv bE bF d
      (symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
        (recoverSymmetricCoefficientAffine E F hE hF d η hη U bE bF)) j).val =
      sheafAffineGenericPolynomial η hE.quasiCoherent hF.quasiCoherent U bE bF j := by
  have h := (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d).apply_symm_apply
    (sheafAffineBoundedNaturalMap η d hη hE.quasiCoherent hF.quasiCoherent U bE bF)
  have hp := congrArg (fun q => ConstrainedChanges.PolynomialNaturalMaps.extract q.val j) h
  change ConstrainedChanges.PolynomialNaturalMaps.extract
      (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d
        (recoverSymmetricCoefficientAffine E F hE hF d η hη U bE bF)).val j =
    ConstrainedChanges.PolynomialNaturalMaps.extract
      (sheafAffinePolynomialNaturalMap η hE.quasiCoherent hF.quasiCoherent U bE bF) j at hp
  rw [symmetricCoefficientSheaf_freeChartNaturalEquiv_extract,
    sheafAffinePolynomialNaturalMap_extract] at hp
  exact hp

/-- Restricting the coefficient-ring algebra structure identifies the original two spectrum tests. -/
private theorem affineTest_restrict_base (U W : X.affineOpens) (inside : W.1 ≤ U.1)
    (S : Type u) [CommRing S] [Algebra Γ(X, W.1) S] :
    letI : Algebra Γ(X, U.1) S :=
      ((algebraMap Γ(X, W.1) S).comp (X.presheaf.map (homOfLE inside).op).hom).toAlgebra
    sheafAffineAlgebraTest U S = sheafAffineAlgebraTest W S := by
  let ρ := X.presheaf.map (homOfLE inside).op
  let α : Γ(X, U.1) →+* S := (algebraMap Γ(X, W.1) S).comp ρ.hom
  letI : Algebra Γ(X, U.1) S := α.toAlgebra
  change Spec.map (CommRingCat.ofHom α) ≫ U.property.fromSpec =
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.1) S)) ≫ W.property.fromSpec
  have hα : CommRingCat.ofHom α = ρ ≫ CommRingCat.ofHom (algebraMap Γ(X, W.1) S) := rfl
  rw [hα, Spec.map_comp, Category.assoc, U.property.map_fromSpec W.property]

/-- Pullback of a restricted global section is the original global adjunction-unit section. -/
private theorem affinePullbackSectionsMap_of_top {Y : Scheme.{u}} [IsAffine Y]
    (f : Y ⟶ X) (M : X.Modules) (U : X.affineOpens)
    (inside : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U.1) (x : M.val.obj (op ⊤)) :
    affinePullbackSectionsMap f M U ⟨⊤, isAffineOpen_top _⟩ inside
        (M.val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op x) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) x := by
  rw [affinePullbackSectionsMap_apply]
  let P := (Scheme.Modules.pullback f).obj M
  have hn := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val
      (homOfLE (show U.1 ≤ ⊤ from le_top)).op x
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1))
      (M.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op x) =
    P.presheaf.map (homOfLE (f.preimage_mono (show U.1 ≤ ⊤ from le_top))).op
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) x) at hn
  have mapped := congrArg (fun y => P.presheaf.map (homOfLE inside).op y) hn
  have hr : P.presheaf.map (homOfLE (f.preimage_mono (show U.1 ≤ ⊤ from le_top))).op ≫
      P.presheaf.map (homOfLE inside).op = 𝟙 (P.presheaf.obj (op ⊤)) := by
    rw [← CategoryTheory.Functor.map_comp]
    have hi : (homOfLE (f.preimage_mono (show U.1 ≤ ⊤ from le_top))).op ≫
        (homOfLE inside).op = 𝟙 (op (⊤ : Y.Opens)) := Subsingleton.elim _ _
    rw [hi]
    exact P.presheaf.map_id _
  exact mapped.trans (congrArg (fun k => k
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) x)) hr)

/-- Generic polynomial-algebra inputs separate actual coefficient sections,
including over finite rings and for empty input or output indices. -/
private theorem freeChart_generic_injective (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ)
    (c c' : (symmetricCoefficientSheaf E F d).val.obj (op U.1))
    (h : (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c).val.app
        (MvPolynomial ι Γ(X, U.1)) MvPolynomial.X =
      (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c').val.app
        (MvPolynomial ι Γ(X, U.1)) MvPolynomial.X) : c = c' := by
  apply (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d).injective
  apply Subtype.ext
  apply ConstrainedChanges.PolynomialNaturalMaps.polynomialEquiv.symm.injective
  exact h

/-- Actual structure-module points respect pullback composition with the canonical unit comparison. -/
private theorem unitPointPullback_comp {T T' : Scheme.{u}} (g : T ⟶ X)
    (f : T' ⟶ T) (M : X.Modules) (a : unitModule X ⟶ M) :
    (RealizationFamilies.unitModulePullbackIso f).inv ≫
        (Scheme.Modules.pullback f).map
          ((RealizationFamilies.unitModulePullbackIso g).inv ≫ (Scheme.Modules.pullback g).map a) ≫
        (Scheme.Modules.pullbackComp f g).hom.app M =
      (RealizationFamilies.unitModulePullbackIso (f ≫ g)).inv ≫
        (Scheme.Modules.pullback (f ≫ g)).map a := by
  have hu : (RealizationFamilies.unitModulePullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map (RealizationFamilies.unitModulePullbackIso g).inv ≫
      (Scheme.Modules.pullbackComp f g).hom.app (unitModule X) =
        (RealizationFamilies.unitModulePullbackIso (f ≫ g)).inv := by
    apply (cancel_mono (RealizationFamilies.unitModulePullbackIso (f ≫ g)).hom).mp
    simp only [Category.assoc]
    rw [← RealizationFamilies.unitModulePullbackIso_comp g f]
    simp only [Iso.map_inv_hom_id_assoc, Iso.inv_hom_id]
  simp only [Functor.map_comp, Category.assoc]
  have hn := (Scheme.Modules.pullbackComp f g).hom.naturality a
  change (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) ≫
      (Scheme.Modules.pullbackComp f g).hom.app M =
    (Scheme.Modules.pullbackComp f g).hom.app (unitModule X) ≫
      (Scheme.Modules.pullback (f ≫ g)).map a at hn
  rw [hn]
  simpa only [Category.assoc] using congrArg
    (fun k => k ≫ (Scheme.Modules.pullback (f ≫ g)).map a) hu

/-- The original local dual map evaluates by precomposing the original module morphism. -/
private theorem dualMap_eval_section {E E' : X.Modules} (q : E' ⟶ E)
    (U : X.Opensᵒᵖ) (a : (MinimalScheme.dualModule E).val.obj U)
    (m : E'.val.obj U) :
    moduleHomEval E' (unitModule X) U.unop ((MinimalScheme.dualMap q).val.app U a) m =
      moduleHomEval E (unitModule X) U.unop a (q.val.app U m) := by
  have h : (MinimalScheme.dualMap q).val.app U a =
      (moduleHomPrecomp q (unitModule X)).val.app U a := by
    apply (moduleHomSectionsEquiv E' (unitModule X) U.unop).injective
    exact (MinimalScheme.dualMap_sections q U.unop a).trans
      (moduleHomSectionsEquiv_precomp q (unitModule X) U.unop a).symm
  rw [h]
  exact LinearMap.congr_fun (moduleHomEval_precomp q (unitModule X) U.unop a) m

/-- Actual homogeneous dual evaluation commutes with precomposition of the original input. -/
private theorem symmetricDegreeEvaluateAtPoint_precomp {E E' : X.Modules}
    (q : E' ⟶ E) (x : unitModule X ⟶ E') (n : ℕ) :
    symmetricDegreeSheafMap (MinimalScheme.dualMap q) n ≫
        symmetricDegreeEvaluateAtPoint E' x n =
      symmetricDegreeEvaluateAtPoint E (x ≫ q) n := by
  apply symmetricDegreeSheaf_hom_ext_pure
  intro U a
  change (symmetricDegreeEvaluateAtPoint E' x n).val.app U
      ((symmetricDegreeSheafMap (MinimalScheme.dualMap q) n).val.app U
        (symmetricDegreePure (MinimalScheme.dualModule E) n U a)) = _
  rw [symmetricDegreeSheafMap_pure, symmetricDegreeEvaluateAtPoint_pure,
    symmetricDegreeEvaluateAtPoint_pure]
  change (∏ i, (show X.presheaf.obj U from
      moduleHomEval E' (unitModule X) U.unop ((MinimalScheme.dualMap q).val.app U (a i))
        (x.val.app U (1 : X.presheaf.obj U)))) =
    ∏ i, (show X.presheaf.obj U from moduleHomEval E (unitModule X) U.unop (a i)
      (q.val.app U (x.val.app U (1 : X.presheaf.obj U))))
  apply Finset.prod_congr rfl
  intro i _
  exact dualMap_eval_section q U (a i) (x.val.app U (1 : X.presheaf.obj U))

/-- Actual evaluation of the finite dual-degree sum commutes with input precomposition. -/
private theorem boundedSymmetricDualEvaluateAtPoint_precomp {E E' : X.Modules}
    (q : E' ⟶ E) (d : ℕ) (x : unitModule X ⟶ E') :
    boundedDualSheafMap q d ≫ boundedSymmetricDualEvaluateAtPoint E' d x =
      boundedSymmetricDualEvaluateAtPoint E d (x ≫ q) := by
  apply CategoryTheory.Limits.Sigma.hom_ext
  intro i
  change symmetricDegreeBoundedInclusion E d i.down ≫
      (boundedDualSheafMap q d ≫ boundedSymmetricDualEvaluateAtPoint E' d x) =
    symmetricDegreeBoundedInclusion E d i.down ≫
      boundedSymmetricDualEvaluateAtPoint E d (x ≫ q)
  rw [← Category.assoc, boundedDualSheafMap_inclusion, Category.assoc,
    boundedSymmetricDualEvaluateAtPoint_inclusion,
    boundedSymmetricDualEvaluateAtPoint_inclusion,
    symmetricDegreeEvaluateAtPoint_precomp]

/-- Evaluation is contravariant in the actual input and covariant in the actual output. -/
theorem coefficientEvaluationMap_naturality {E E' F F' : X.Modules}
    (q : E' ⟶ E) (v : F ⟶ F') (d : ℕ) (x : unitModule X ⟶ E') :
    tensorModuleMap v (boundedDualSheafMap q d) ≫ coefficientEvaluationMap E' F' d x =
      coefficientEvaluationMap E F d (x ≫ q) ≫ v := by
  unfold coefficientEvaluationMap
  rw [← Category.assoc, ← tensorModuleMap_comp, Category.comp_id,
    boundedSymmetricDualEvaluateAtPoint_precomp]
  calc
    tensorModuleMap v (boundedSymmetricDualEvaluateAtPoint E d (x ≫ q)) ≫
        (tensorModuleRightUnit F').hom =
      tensorModuleMap (𝟙 F) (boundedSymmetricDualEvaluateAtPoint E d (x ≫ q)) ≫
        tensorModuleMap v (𝟙 (unitModule X)) ≫ (tensorModuleRightUnit F').hom := by
          rw [← Category.assoc, ← tensorModuleMap_comp, Category.id_comp, Category.comp_id]
    _ = _ := by rw [tensorModuleRightUnit_naturality, Category.assoc]

/-- The actual coefficient point is unchanged by restricting its source coefficient section. -/
private theorem coefficientAffineTestPoint_restrict (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U V : X.affineOpens)
    (inside : V.1 ≤ U.1) (hV : (⊤ : T.Opens) ≤ g ⁻¹ᵁ V.1)
    (hU : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    coefficientAffineTestPoint E F hE hF d T g V hV
        ((symmetricCoefficientSheaf E F d).val.map (homOfLE inside).op c) =
      coefficientAffineTestPoint E F hE hF d T g U hU c := by
  let C := symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
    ((Scheme.Modules.pullback g).obj F) d
  apply C.unitHomEquiv.injective
  apply (moduleSectionsTopEquiv C).injective
  rw [coefficientAffineTestPoint_top, coefficientAffineTestPoint_top]
  exact congrArg ((symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤))
    (affinePullbackSectionsMap_restrict g (symmetricCoefficientSheaf E F d) U V
      ⟨⊤, isAffineOpen_top T⟩ inside hV hU c)

/-- Actual coefficient evaluation is unchanged by restricting the source affine chart. -/
private theorem coefficientAffineTestEvaluate_restrict (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U V : X.affineOpens)
    (inside : V.1 ≤ U.1) (hV : (⊤ : T.Opens) ≤ g ⁻¹ᵁ V.1)
    (hU : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) (x : ModulePoint E g) :
    coefficientAffineTestEvaluate E F hE hF d T g V hV
        ((symmetricCoefficientSheaf E F d).val.map (homOfLE inside).op c) x =
      coefficientAffineTestEvaluate E F hE hF d T g U hU c x := by
  unfold coefficientAffineTestEvaluate
  rw [coefficientAffineTestPoint_restrict]

/-- The local coefficient point of a restricted global section is its actual global pullback point. -/
private theorem coefficientAffineTestPoint_global (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U : X.affineOpens)
    (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    coefficientAffineTestPoint E F hE hF d T g U inside
        ((symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op c) =
      symmetricCoefficientPointPullback E F hE hF d c g := by
  let C := symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
    ((Scheme.Modules.pullback g).obj F) d
  apply C.unitHomEquiv.injective
  apply (moduleSectionsTopEquiv C).injective
  rw [coefficientAffineTestPoint_top, symmetricCoefficientPointPullback_top]
  exact congrArg ((symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤))
    (affinePullbackSectionsMap_of_top g (symmetricCoefficientSheaf E F d) U inside c)

/-- Transport actual local-coefficient evaluation along equality of the original base morphisms. -/
private theorem coefficientAffineTestEvaluate_base_eq (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] {g g' : T ⟶ X} (same : g = g')
    (U : X.affineOpens) (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (inside' : (⊤ : T.Opens) ≤ g' ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1))
    (η : SheafNaturalMap E F)
    (h : ∀ x : ModulePoint E g,
      coefficientAffineTestEvaluate E F hE hF d T g U inside c x = η.app T g x) :
    ∀ x : ModulePoint E g',
      coefficientAffineTestEvaluate E F hE hF d T g' U inside' c x = η.app T g' x := by
  cases same
  exact h

/-- Successive restrictions of the actual module presheaf equal the direct restriction. -/
private theorem module_restrict_comp (C : X.Modules) (U V W : X.Opens)
    (hUV : V ≤ U) (hVW : W ≤ V) (hUW : W ≤ U) (x : C.val.obj (op U)) :
    C.val.map (homOfLE hVW).op (C.val.map (homOfLE hUV).op x) =
      C.val.map (homOfLE hUW).op x := by
  have h : C.presheaf.map (homOfLE hUV).op ≫ C.presheaf.map (homOfLE hVW).op =
      C.presheaf.map (homOfLE hUW).op := by
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg C.presheaf.map (Subsingleton.elim _ _)
  exact congrArg (fun k => k x) h


/-- Actual recovered local coefficients reproduce the independent family
on every algebra test point, not merely the base-ring points. -/
theorem recoverSymmetricCoefficientAffine_evaluates (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S]
    (x : ModulePoint E (sheafAffineAlgebraTest U S)) :
    coefficientAffineTestEvaluate E F hE hF d (Spec (.of S)) (sheafAffineAlgebraTest U S)
        U (coefficientAffineAlgebraTest_inside U S)
        (recoverSymmetricCoefficientAffine E F hE hF d η hη U bE bF) x =
      η.app (Spec (.of S)) (sheafAffineAlgebraTest U S) x := by
  obtain ⟨v, rfl⟩ := (sheafAffineAlgebraPointEquiv E hE.quasiCoherent U bE S).symm.surjective x
  apply (sheafAffineAlgebraPointEquiv F hF.quasiCoherent U bF S).injective
  rw [coefficientAffineTestEvaluate_freeChart]
  have hc := congrArg (fun q : BoundedPolynomialNaturalMap Γ(X, U.1) ι κ d => q.val.app S v)
    ((symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d).apply_symm_apply
      (sheafAffineBoundedNaturalMap η d hη hE.quasiCoherent hF.quasiCoherent U bE bF))
  exact hc.trans (sheafAffinePolynomialNaturalMap_app η hE.quasiCoherent hF.quasiCoherent U bE bF S v)

/-- Restriction of the actually reconstructed affine coefficient agrees
with reconstruction on every smaller free chart, independently of its basis. -/
theorem recoverSymmetricCoefficientAffine_restrict (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (U W : X.affineOpens) (inside : W.1 ≤ U.1)
    {ι κ ι' κ' : Type u} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1)))
    (bE' : Module.Basis ι' Γ(X, W.1) (E.val.obj (op W.1)))
    (bF' : Module.Basis κ' Γ(X, W.1) (F.val.obj (op W.1))) :
    (symmetricCoefficientSheaf E F d).val.map (homOfLE inside).op
        (recoverSymmetricCoefficientAffine E F hE hF d η hη U bE bF) =
      recoverSymmetricCoefficientAffine E F hE hF d η hη W bE' bF' := by
  let S := MvPolynomial ι' Γ(X, W.1)
  let g := sheafAffineAlgebraTest W S
  let hW := coefficientAffineAlgebraTest_inside W S
  let hU : (⊤ : (Spec (.of S)).Opens) ≤ g ⁻¹ᵁ U.1 := hW.trans (g.preimage_mono inside)
  let cU := recoverSymmetricCoefficientAffine E F hE hF d η hη U bE bF
  let x := (sheafAffineAlgebraPointEquiv E hE.quasiCoherent W bE' S).symm MvPolynomial.X
  have hu : coefficientAffineTestEvaluate E F hE hF d (Spec (.of S)) g U hU cU x =
      η.app (Spec (.of S)) g x := by
    letI : Algebra Γ(X, U.1) S :=
      ((algebraMap Γ(X, W.1) S).comp (X.presheaf.map (homOfLE inside).op).hom).toAlgebra
    have same : sheafAffineAlgebraTest U S = g := affineTest_restrict_base U W inside S
    exact coefficientAffineTestEvaluate_base_eq E F hE hF d (Spec (.of S)) same U
      (coefficientAffineAlgebraTest_inside U S) hU cU η
      (recoverSymmetricCoefficientAffine_evaluates E F hE hF d η hη U bE bF S) x
  have hw := recoverSymmetricCoefficientAffine_evaluates E F hE hF d η hη W bE' bF' S x
  have he := (coefficientAffineTestEvaluate_restrict E F hE hF d (Spec (.of S)) g U W
    inside hW hU cU x).trans (hu.trans hw.symm)
  apply freeChart_generic_injective E F hE hF W bE' bF' d
  have hp := congrArg (sheafAffineAlgebraPointEquiv F hF.quasiCoherent W bF' S) he
  rw [coefficientAffineTestEvaluate_freeChart, coefficientAffineTestEvaluate_freeChart] at hp
  exact hp

/-- The actual recovered coefficient attached to one member of the small free affine cover. -/
private def freeChartRecovered (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (i : FreeAffineCharts E F) : (symmetricCoefficientSheaf E F d).val.obj (op i.1.1) :=
  recoverSymmetricCoefficientAffine E F hE hF d η hη i.1 i.2.2.2.1 i.2.2.2.2

/-- Generic evaluation on a common free refinement proves actual overlap compatibility. -/
private theorem freeChartRecovered_compatible (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η) :
    TopCat.Presheaf.IsCompatible (symmetricCoefficientSheaf E F d).presheaf
      (fun i : FreeAffineCharts E F => i.1.1) (freeChartRecovered E F hE hF d η hη) := by
  intro i j
  let C := symmetricCoefficientSheaf E F d
  apply C.isSheaf.section_ext
  intro x hx
  obtain ⟨W, hW, hxW, m, n, ⟨bE⟩, ⟨bF⟩⟩ :=
    exists_common_affine_bases E F hE hF (i.1.1 ⊓ j.1.1) x hx
  refine ⟨W.1, hW, hxW, ?_⟩
  change C.val.map (homOfLE hW).op
      (C.val.map (homOfLE inf_le_left).op (freeChartRecovered E F hE hF d η hη i)) =
    C.val.map (homOfLE hW).op
      (C.val.map (homOfLE inf_le_right).op (freeChartRecovered E F hE hF d η hη j))
  rw [module_restrict_comp C i.1.1 (i.1.1 ⊓ j.1.1) W.1 inf_le_left hW (hW.trans inf_le_left),
    module_restrict_comp C j.1.1 (i.1.1 ⊓ j.1.1) W.1 inf_le_right hW (hW.trans inf_le_right)]
  exact (recoverSymmetricCoefficientAffine_restrict E F hE hF d η hη i.1 W
    (hW.trans inf_le_left) i.2.2.2.1 i.2.2.2.2 bE bF).trans
      (recoverSymmetricCoefficientAffine_restrict E F hE hF d η hη j.1 W
        (hW.trans inf_le_right) j.2.2.2.1 j.2.2.2.2 bE bF).symm

/-- Reconstruct the original actual global coefficient section by gluing
the recovered free-chart coefficients using their proved compatibility. -/
def recoverSymmetricCoefficientSection (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η) :
    (symmetricCoefficientSheaf E F d).val.obj (op ⊤) :=
  moduleCoverGlue (symmetricCoefficientSheaf E F d)
    (fun i : FreeAffineCharts E F => i.1.1) ⊤ (freeAffineCharts_cover E F hE hF)
    (freeChartRecovered E F hE hF d η hη) (freeChartRecovered_compatible E F hE hF d η hη)

/-- The actual sheaf gluing restricts to the recovered coefficient of each indexed free chart. -/
private theorem recoverSymmetricCoefficientSection_chart (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (i : FreeAffineCharts E F) :
    (symmetricCoefficientSheaf E F d).val.map (homOfLE (show i.1.1 ≤ ⊤ from le_top)).op
        (recoverSymmetricCoefficientSection E F hE hF d η hη) =
      freeChartRecovered E F hE hF d η hη i :=
  moduleCoverGlue_restrict (symmetricCoefficientSheaf E F d)
    (fun i : FreeAffineCharts E F => i.1.1) ⊤ (freeAffineCharts_cover E F hE hF)
    (freeChartRecovered E F hE hF d η hη) (freeChartRecovered_compatible E F hE hF d η hη) i

/-- The actual global reconstruction has the prescribed local coefficient
on every free affine chart and every actual finite pair of bases. -/
theorem recoverSymmetricCoefficientSection_affine (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) :
    (symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
        (recoverSymmetricCoefficientSection E F hE hF d η hη) =
      recoverSymmetricCoefficientAffine E F hE hF d η hη U bE bF := by
  let C := symmetricCoefficientSheaf E F d
  apply C.isSheaf.section_ext
  intro x hx
  obtain ⟨W, hW, hxW, m, n, ⟨bE'⟩, ⟨bF'⟩⟩ := exists_common_affine_bases E F hE hF U.1 x hx
  let i : FreeAffineCharts E F := ⟨W, m, n, bE', bF'⟩
  refine ⟨W.1, hW, hxW, ?_⟩
  change C.val.map (homOfLE hW).op
      (C.val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
        (recoverSymmetricCoefficientSection E F hE hF d η hη)) =
    C.val.map (homOfLE hW).op (recoverSymmetricCoefficientAffine E F hE hF d η hη U bE bF)
  rw [module_restrict_comp C ⊤ U.1 W.1 le_top hW le_top,
    recoverSymmetricCoefficientSection_chart E F hE hF d η hη i]
  exact (recoverSymmetricCoefficientAffine_restrict E F hE hF d η hη U W hW bE bF bE' bF').symm

/-- On every coefficient algebra, the actual global coefficient operation has its original free-chart readout. -/
private theorem symmetricCoefficientSectionApp_affine (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (v : ι → S) :
    sheafAffineAlgebraPointEquiv F hF.quasiCoherent U bF S
      (symmetricCoefficientSectionApp E F hE hF d c (Spec (.of S)) (sheafAffineAlgebraTest U S)
        ((sheafAffineAlgebraPointEquiv E hE.quasiCoherent U bE S).symm v)) =
      (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d
        ((symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op c)).val.app S v := by
  rw [← coefficientAffineTestEvaluate_freeChart]
  unfold coefficientAffineTestEvaluate symmetricCoefficientSectionApp
  rw [coefficientAffineTestPoint_global]


/-- The actual global coefficient operation has the original degree bound at every free-chart generic point. -/
private theorem symmetricCoefficientSectionApp_degree (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (j : κ) :
    (sheafAffineAlgebraPointEquiv F hF.quasiCoherent U bF (MvPolynomial ι Γ(X, U.1))
      (symmetricCoefficientSectionApp E F hE hF d c (Spec (.of (MvPolynomial ι Γ(X, U.1))))
        (sheafAffineAlgebraTest U (MvPolynomial ι Γ(X, U.1)))
        ((sheafAffineAlgebraPointEquiv E hE.quasiCoherent U bE
          (MvPolynomial ι Γ(X, U.1))).symm MvPolynomial.X)) j).totalDegree ≤ d := by
  rw [congrFun (symmetricCoefficientSectionApp_affine E F hE hF d c U bE bF
    (MvPolynomial ι Γ(X, U.1)) MvPolynomial.X) j]
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    ((symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d
      ((symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op c)).property j)

/-- Actual coefficient points respect pullback composition and its original input/output comparisons. -/
private theorem symmetricCoefficientPointPullback_comp (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T) :
    (RealizationFamilies.unitModulePullbackIso f).inv ≫
        (Scheme.Modules.pullback f).map (symmetricCoefficientPointPullback E F hE hF d c g) ≫
        (symmetricCoefficientPullbackIso f ((Scheme.Modules.pullback g).obj E)
          ((Scheme.Modules.pullback g).obj F) hE.pullback hF.pullback d).hom =
      symmetricCoefficientPointPullback E F hE hF d c (f ≫ g) ≫
        tensorModuleMap ((Scheme.Modules.pullbackComp f g).inv.app F)
          (boundedDualSheafMap ((Scheme.Modules.pullbackComp f g).hom.app E) d) := by
  have hc : (Scheme.Modules.pullback f).map (symmetricCoefficientPullbackIso g E F hE hF d).hom ≫
      (symmetricCoefficientPullbackIso f ((Scheme.Modules.pullback g).obj E)
        ((Scheme.Modules.pullback g).obj F) hE.pullback hF.pullback d).hom =
      (Scheme.Modules.pullbackComp f g).hom.app (symmetricCoefficientSheaf E F d) ≫
        (symmetricCoefficientPullbackIso (f ≫ g) E F hE hF d).hom ≫
          tensorModuleMap ((Scheme.Modules.pullbackComp f g).inv.app F)
            (boundedDualSheafMap ((Scheme.Modules.pullbackComp f g).hom.app E) d) := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp f g).inv.app
      (symmetricCoefficientSheaf E F d))).mp
    simpa only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] using
      symmetricCoefficientPullbackIso_comp g f E F hE hF d
  unfold symmetricCoefficientPointPullback
  simp only [Functor.map_comp, Category.assoc]
  rw [hc]
  have hu := unitPointPullback_comp g f (symmetricCoefficientSheaf E F d)
    (topSectionUnitHom (symmetricCoefficientSheaf E F d) c)
  simpa only [Functor.map_comp, Category.assoc] using congrArg
    (fun k => k ≫ (symmetricCoefficientPullbackIso (f ≫ g) E F hE hF d).hom ≫
      tensorModuleMap ((Scheme.Modules.pullbackComp f g).inv.app F)
        (boundedDualSheafMap ((Scheme.Modules.pullbackComp f g).hom.app E) d)) hu

/-- The original actual coefficient operation is natural under every
morphism of original test schemes, with the canonical composition comparison. -/
def symmetricCoefficientSectionNaturalMap (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) : SheafNaturalMap E F where
  app := symmetricCoefficientSectionApp E F hE hF d c
  naturality g f x := by
    let G := Scheme.Modules.pullback g
    let H := Scheme.Modules.pullback f
    let k := Scheme.Modules.pullbackComp f g
    let x' := (RealizationFamilies.unitModulePullbackIso f).inv ≫ H.map x
    have he := coefficientEvaluationMap_pullback f (G.obj E) (G.obj F) hE.pullback hF.pullback d x
    have ht := coefficientEvaluationMap_naturality (k.hom.app E) (k.inv.app F) d x'
    change (RealizationFamilies.unitModulePullbackIso f).inv ≫
      H.map (symmetricCoefficientPointPullback E F hE hF d c g ≫
        coefficientEvaluationMap (G.obj E) (G.obj F) d x) ≫ k.hom.app F =
      symmetricCoefficientPointPullback E F hE hF d c (f ≫ g) ≫
        coefficientEvaluationMap _ _ d (x' ≫ k.hom.app E)
    rw [Functor.map_comp, ← he]
    have hp := symmetricCoefficientPointPullback_comp E F hE hF d c g f
    have hp' := congrArg (fun q => q ≫ coefficientEvaluationMap (H.obj (G.obj E))
      (H.obj (G.obj F)) d x' ≫ k.hom.app F) hp
    have ht' := congrArg (fun q => symmetricCoefficientPointPullback E F hE hF d c (f ≫ g) ≫
      q ≫ k.hom.app F) ht
    calc
      _ = symmetricCoefficientPointPullback E F hE hF d c (f ≫ g) ≫
          tensorModuleMap (k.inv.app F) (boundedDualSheafMap (k.hom.app E) d) ≫
            coefficientEvaluationMap (H.obj (G.obj E)) (H.obj (G.obj F)) d x' ≫ k.hom.app F := by
              simpa only [Category.assoc] using hp'
      _ = _ := by simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using ht'

/-- The actual coefficient operation satisfies the independent generic
bound on every free affine chart. -/
theorem symmetricCoefficientSectionNaturalMap_degreeLE (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    HasSheafDegreeLE E F d (symmetricCoefficientSectionNaturalMap E F hE hF d c) := by
  intro _qcE _qcF U ι κ _ _ bE bF j
  exact symmetricCoefficientSectionApp_degree E F hE hF d c U bE bF j

/-- Recovering a free-chart coefficient from its actual global evaluation returns the original restriction. -/
private theorem recoverSymmetricCoefficientAffine_section (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) :
    recoverSymmetricCoefficientAffine E F hE hF d
        (symmetricCoefficientSectionNaturalMap E F hE hF d c)
        (symmetricCoefficientSectionNaturalMap_degreeLE E F hE hF d c) U bE bF =
      (symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op c := by
  apply freeChart_generic_injective E F hE hF U bE bF d
  funext j
  change ConstrainedChanges.PolynomialNaturalMaps.extract
      (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d
        (recoverSymmetricCoefficientAffine E F hE hF d
          (symmetricCoefficientSectionNaturalMap E F hE hF d c)
          (symmetricCoefficientSectionNaturalMap_degreeLE E F hE hF d c) U bE bF)).val j = _
  rw [symmetricCoefficientSheaf_freeChartNaturalEquiv_extract,
    recoverSymmetricCoefficientAffine_generic]
  exact congrFun (symmetricCoefficientSectionApp_affine E F hE hF d c U bE bF
    (MvPolynomial ι Γ(X, U.1)) MvPolynomial.X) j

/-- Reconstructing from the actual coefficient operation returns its original global section. -/
theorem recoverSymmetricCoefficientSection_apply (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    recoverSymmetricCoefficientSection E F hE hF d
        (symmetricCoefficientSectionNaturalMap E F hE hF d c)
        (symmetricCoefficientSectionNaturalMap_degreeLE E F hE hF d c) = c := by
  let C := symmetricCoefficientSheaf E F d
  apply C.isSheaf.section_ext
  intro x _
  obtain ⟨U, _, hx, m, n, ⟨bE⟩, ⟨bF⟩⟩ :=
    exists_common_affine_bases E F hE hF ⊤ x (Set.mem_univ x)
  refine ⟨U.1, le_top, hx, ?_⟩
  change (symmetricCoefficientSheaf E F d).val.map
      (homOfLE (show U.1 ≤ ⊤ from le_top)).op
        (recoverSymmetricCoefficientSection E F hE hF d
          (symmetricCoefficientSectionNaturalMap E F hE hF d c)
          (symmetricCoefficientSectionNaturalMap_degreeLE E F hE hF d c)) =
    (symmetricCoefficientSheaf E F d).val.map
      (homOfLE (show U.1 ≤ ⊤ from le_top)).op c
  rw [recoverSymmetricCoefficientSection_affine E F hE hF d
    (symmetricCoefficientSectionNaturalMap E F hE hF d c)
    (symmetricCoefficientSectionNaturalMap_degreeLE E F hE hF d c) U bE bF,
    recoverSymmetricCoefficientAffine_section]

/-- The reconstructed actual coefficient returns the independent family
on every test scheme; free chart detection includes the nonaffine tests. -/
theorem symmetricCoefficientSectionNaturalMap_recover (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η) :
    symmetricCoefficientSectionNaturalMap E F hE hF d
        (recoverSymmetricCoefficientSection E F hE hF d η hη) = η := by
  apply SheafNaturalMap.ext_free_affine_tests hE hF
  intro U ι κ _ _ bE bF S _ _ x
  change symmetricCoefficientSectionApp E F hE hF d
      (recoverSymmetricCoefficientSection E F hE hF d η hη)
      (Spec (.of S)) (sheafAffineAlgebraTest U S) x = _
  have hp := coefficientAffineTestPoint_global E F hE hF d (Spec (.of S))
    (sheafAffineAlgebraTest U S) U (coefficientAffineAlgebraTest_inside U S)
    (recoverSymmetricCoefficientSection E F hE hF d η hη)
  unfold symmetricCoefficientSectionApp
  rw [← hp]
  change coefficientAffineTestEvaluate E F hE hF d (Spec (.of S))
      (sheafAffineAlgebraTest U S) U (coefficientAffineAlgebraTest_inside U S)
      ((symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
        (recoverSymmetricCoefficientSection E F hE hF d η hη)) x = _
  rw [recoverSymmetricCoefficientSection_affine E F hE hF d η hη U bE bF]
  exact recoverSymmetricCoefficientAffine_evaluates E F hE hF d η hη U bE bF S x

/-- Actual global bounded symmetric coefficients classify independently
specified bounded natural operations on every original test scheme. -/
def symmetricCoefficientSheafNaturalEquiv (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (symmetricCoefficientSheaf E F d).val.obj (op ⊤) ≃
      {η : SheafNaturalMap E F // HasSheafDegreeLE E F d η} where
  toFun c := ⟨symmetricCoefficientSectionNaturalMap E F hE hF d c,
    symmetricCoefficientSectionNaturalMap_degreeLE E F hE hF d c⟩
  invFun η := recoverSymmetricCoefficientSection E F hE hF d η.val η.property
  left_inv c := recoverSymmetricCoefficientSection_apply E F hE hF d c
  right_inv η := Subtype.ext (symmetricCoefficientSectionNaturalMap_recover E F hE hF d η.val η.property)

/-- Each actual free-chart monomial coefficient is read from the original
independent natural family at its polynomial-algebra generic point. -/
theorem symmetricCoefficientSheafNaturalEquiv_monomial (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (j : κ)
    (ν : BoundedMonomial ι d) :
    (boundedPolynomialEquiv Γ(X, U.1) ι d).symm
      (symmetricCoefficientBasisPolynomialEquiv bE bF d
        (symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
          ((symmetricCoefficientSheaf E F d).val.map
            (homOfLE (show U.1 ≤ ⊤ from le_top)).op c)) j) ν =
      MvPolynomial.coeff ν.val
        (sheafAffineGenericPolynomial (symmetricCoefficientSheafNaturalEquiv E F hE hF d c).val
          hE.quasiCoherent hF.quasiCoherent U bE bF j) := by
  rw [boundedPolynomialEquiv_symm_apply]
  have h := congrFun (symmetricCoefficientSectionApp_affine E F hE hF d c U bE bF
    (MvPolynomial ι Γ(X, U.1)) MvPolynomial.X) j
  have he := symmetricCoefficientSheaf_freeChartNaturalEquiv_extract E F hE hF U bE bF d
    ((symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op c) j
  exact congrArg (MvPolynomial.coeff ν.val) (he.symm.trans h.symm)

/-- Whole inverse recovery retains every actual test-scheme value,
including those whose test scheme is not affine. -/
theorem symmetricCoefficientSheafNaturalEquiv_recover_app (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η)
    (T : Scheme.{u}) (g : T ⟶ X) (x : ModulePoint E g) :
    symmetricCoefficientSectionApp E F hE hF d
        ((symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm ⟨η, hη⟩) T g x =
      η.app T g x :=
  congrArg (fun a : SheafNaturalMap E F => a.app T g x)
    (symmetricCoefficientSectionNaturalMap_recover E F hE hF d η hη)

end SheafCharts

end SHIGURE.PolynomialRealizations
