import Formal.SHIGURE.Part2.Schemes.FppfModuleCokernelExactness
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOriginalAffineQuotients
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualImageQuotientSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLocalLawCharts

/-! # Full original residual source sections and the actual Law kernel

The original local Law charts identify the native module cokernel.
Cartesian source and ambient transitions transport that identification
along the original test cover. Faithful fppf descent then gives the
cokernel globally and affine sections recover its full source range.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualSourceKernelSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualOnStack ResidualPieceSources ResidualCharts ResidualProjectionIdeals
open ResidualOriginalAffineQuotients ResidualImageQuotientSections ResidualLocalLawCharts
open FppfModuleCokernelExactness
universe u

/-- Naturality API for `algebra_module_naturality`, passing the supplied
algebra transition square to underlying modules and direct images. -/
private theorem underlying_naturality {X Y : Scheme.{u}} (f : Y ⟶ X)
    {C D : Under X.sheaf} {C' D' : Under Y.sheaf}
    (tC : C ⟶ (pushforwardAlgebra f).obj C') (tD : D ⟶ (pushforwardAlgebra f).obj D')
    (p : C ⟶ D) (p' : C' ⟶ D')
    (h : p ≫ tD = tC ≫ (pushforwardAlgebra f).map p') :
    (algebraUnderlyingFunctor X).map p ≫ algebraUnderlyingDirectImageMap f tD =
      algebraUnderlyingDirectImageMap f tC ≫
        (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map p') := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  exact congrArg (fun a : C ⟶ (pushforwardAlgebra f).obj D' => a.right.val.app (op U) x) h

/-- Adjunction API for `algebra_module_naturality`, transporting the supplied
right-adjoint naturality square to its left-adjoint square. -/
private theorem mates_natural {K L : Type*} [Category K] [Category L]
    {F : K ⥤ L} {G : L ⥤ K} (adj : F ⊣ G) {M N : K} {M' N' : L}
    (p : M ⟶ N) (p' : M' ⟶ N') (tM : F.obj M ⟶ M') (tN : F.obj N ⟶ N')
    (h : p ≫ adj.homEquiv _ _ tN = adj.homEquiv _ _ tM ≫ G.map p') :
    F.map p ≫ tN = tM ≫ p' := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  exact h

/-- Module-family API for `originalLawProjection_module_natural`, deriving
pullback compatibility from the supplied algebra transition square. -/
private theorem algebra_module_naturality {F : StackGeometry.SchemePF.{u}}
    (C D : QuasiCoherentAlgebraOnStack F) {S T : CoGrothendieck F} (f : S ⟶ T)
    (p : (C.algebra T).algebraSheaf ⟶ (D.algebra T).algebraSheaf)
    (p' : (C.algebra S).algebraSheaf ⟶ (D.algebra S).algebraSheaf)
    (h : p ≫ D.transition f = C.transition f ≫ (pushforwardAlgebra f.base).map p') :
    (Scheme.Modules.pullback f.base).map ((algebraUnderlyingFunctor T.base).map p) ≫
      (algebraModuleOnStack D).transition f =
        (algebraModuleOnStack C).transition f ≫ (algebraUnderlyingFunctor S.base).map p' := by
  apply mates_natural (Scheme.Modules.pullbackPushforwardAdjunction f.base)
  change (algebraUnderlyingFunctor T.base).map p ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction f.base).homEquiv
      ((algebraModuleOnStack D).module T) ((algebraModuleOnStack D).module S)
      ((algebraModuleOnStack D).transition f)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f.base).homEquiv
      ((algebraModuleOnStack C).module T) ((algebraModuleOnStack C).module S)
      ((algebraModuleOnStack C).transition f)) ≫
      (Scheme.Modules.pushforward f.base).map ((algebraUnderlyingFunctor S.base).map p')
  rw [algebraModuleOnStack_transition_homEquiv, algebraModuleOnStack_transition_homEquiv]
  exact underlying_naturality f.base (C.transition f) (D.transition f) p p' h

/-- Annihilation API for `originalResidualInclusion_projection`, transporting
the residual quotient relation through the supplied recovery isomorphism. -/
private theorem recovered_projection_kills {X : Scheme.{u}} (E : X.Modules) (C : Under X.sheaf)
    (i : E ⟶ algebraUnderlyingModule C) (D : Under X.sheaf)
    (recovery : D ≅ ResidualAlgebra.quotient E C i) :
    i ≫ (algebraUnderlyingFunctor X).map (ResidualAlgebra.quotientπ E C i ≫ recovery.inv) = 0 := by
  rw [Functor.map_comp, ← Category.assoc, ResidualAlgebra.quotientπ_kills, zero_comp]

/-- Affine exactness API for `chart_kernel_range`; the supplied kernel
coordinates and epimorphic source factorization identify the kernel with the full source range. -/
private theorem kernel_range_of_chart_coordinates {X : Scheme.{u}}
    (E : X.Modules) (qcE : IsQuasiCoherentModule E) (C D : Under X.sheaf)
    (N : X.Modules) (qcN : IsQuasiCoherentModule N) (q : E ⟶ N) [Epi q]
    (j : N ⟶ algebraUnderlyingModule C) (i : E ⟶ algebraUnderlyingModule C)
    (factor : q ≫ j = i) (p : C ⟶ D) (U : X.affineOpens)
    (A : Type u) [CommRing A] (I : Ideal A) (e : A ≃+* C.right.val.obj (op U.1))
    (source : I ≃ N.val.obj (op U.1))
    (coordinates : ∀ a : I, j.val.app (op U.1) (source a) = e a)
    (kernel : RingHom.ker (p.right.val.app (op U.1)).hom = I.map e.toRingHom) :
    LinearMap.ker (((algebraUnderlyingFunctor X).map p).val.app (op U.1)).hom =
      LinearMap.range (i.val.app (op U.1)).hom := by
  subst i
  ext x
  change p.right.val.app (op U.1) x = 0 ↔ ∃ y, (q ≫ j).val.app (op U.1) y = x
  have hk : p.right.val.app (op U.1) x = 0 ↔ x ∈ I.map e.toRingHom :=
    Iff.of_eq (congrArg (fun J : Ideal (C.right.val.obj (op U.1)) => x ∈ J) kernel)
  have hr := ResidualAlgebraAffineChartQuotients.affine_source_range qcE qcN q C j U A I e source coordinates x
  exact (hk.trans (Ideal.symm_apply_mem_of_equiv_iff (I := I) (f := e)
    (y := (show C.right.val.obj (op U.1) from x))).symm).trans hr.symm

/-- Descent API for `originalResidualCokernel_isIso`, transporting the supplied
local cokernel isomorphisms through Cartesian transitions and a faithful fppf cover. -/
private theorem family_cokernel_isIso {F : StackGeometry.SchemePF.{u}}
    (E M N : ModuleOnStackData F)
    (qcE : E.IsQuasiCoherent) (qcM : M.IsQuasiCoherent) (qcN : N.IsQuasiCoherent)
    (cartE : E.IsCartesian) (cartM : M.IsCartesian) (cartN : N.IsCartesian)
    (i : ∀ T, E.module T ⟶ M.module T) (p : ∀ T, M.module T ⟶ N.module T)
    (hi : ∀ T, i T ≫ p T = 0)
    (iNatural : ∀ {S T : CoGrothendieck F} (f : S ⟶ T),
      (Scheme.Modules.pullback f.base).map (i T) ≫ M.transition f = E.transition f ≫ i S)
    (pNatural : ∀ {S T : CoGrothendieck F} (f : S ⟶ T),
      (Scheme.Modules.pullback f.base).map (p T) ≫ N.transition f = M.transition f ≫ p S)
    (T : CoGrothendieck F) (cover : FppfCover.{u,u} T.base)
    (fiber : ∀ a, F.obj (.mk (op (cover.X a))))
    (arrow : ∀ a, (⟨cover.X a, fiber a⟩ : CoGrothendieck F) ⟶ T)
    (base : ∀ a, (arrow a).base = cover.f a)
    (localIso : ∀ a, IsIso (cokernel.desc (i ⟨cover.X a, fiber a⟩)
      (p ⟨cover.X a, fiber a⟩) (hi ⟨cover.X a, fiber a⟩))) :
    IsIso (cokernel.desc (i T) (p T) (hi T)) := by
  apply cokernelDesc_isIso_of_fppfPullbacks (i T) (p T) (hi T) (qcE T) (qcM T) (qcN T) cover
  intro a
  let f := arrow a
  haveI := cartE f
  haveI := cartM f
  haveI := cartN f
  haveI := localIso a
  have h := cokernelDesc_isIso_of_isoSquares
    ((Scheme.Modules.pullback f.base).map (i T)) ((Scheme.Modules.pullback f.base).map (p T))
    (by rw [← (Scheme.Modules.pullback f.base).map_comp, hi, (Scheme.Modules.pullback f.base).map_zero])
    (i ⟨cover.X a, fiber a⟩) (p ⟨cover.X a, fiber a⟩) (hi ⟨cover.X a, fiber a⟩)
    (asIso (E.transition f)) (asIso (M.transition f)) (asIso (N.transition f))
    (iNatural f) (pNatural f)
  have transport := congrArg (fun g : cover.X a ⟶ T.base =>
    IsIso (cokernel.desc ((Scheme.Modules.pullback g).map (i T))
      ((Scheme.Modules.pullback g).map (p T))
      (by rw [← (Scheme.Modules.pullback g).map_comp, hi, (Scheme.Modules.pullback g).map_zero])))
      (base a)
  exact transport.mp h

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original Law projection is a natural map of the native underlying module families. -/
theorem originalLawProjection_module_natural {S T : CoGrothendieck F} (f : S ⟶ T) :
    (Scheme.Modules.pullback f.base).map ((algebraUnderlyingFunctor T.base).map
      (originalLawProjection P valid atlas hA T)) ≫
        (algebraModuleOnStack (originalLawAlgebra P valid atlas hA)).transition f =
      (algebraModuleOnStack (P.symmetricAlgebra valid atlas hA)).transition f ≫
        (algebraUnderlyingFunctor S.base).map (originalLawProjection P valid atlas hA S) :=
  algebra_module_naturality _ _ f _ _ (originalLawProjection_natural P valid atlas hA f)

/-- The original full source is annihilated by the actual original Law projection. -/
theorem originalResidualInclusion_projection (T : CoGrothendieck F) :
    originalResidualInclusion P valid atlas hA T ≫
      (algebraUnderlyingFunctor T.base).map (originalLawProjection P valid atlas hA T) = 0 :=
  recovered_projection_kills _ _ _ _ ((originalResidualSourceData P valid atlas hA).sheafIso T)

/-- Coordinate API for `chart_kernel_range`, expressing the original chart
source inclusion in the reconstructed ambient ring. -/
private theorem chart_inclusion_readout (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (a : atlasPieceIdeal P valid atlas hA T c d U) :
    (chartInclusionToAmbient P valid atlas hA T c d).val.app (op U.1)
      (chartSourceAffineEquiv P valid atlas hA T c d U a) = chartAmbientRingEquiv P valid atlas hA T U a := by
  change (residualAmbientIso P valid atlas hA T).inv.val.app (op U.1)
    ((chartInclusion P valid atlas hA T c d).val.app (op U.1)
      (chartSourceAffineEquiv P valid atlas hA T c d U a)) = _
  rw [chartSourceAffineEquiv_inclusion]
  rfl

/-- Exactness API for `chart_cokernel_isIso`, combining the valid chart
projection kernel with the generated epimorphic map from the full original source. -/
private theorem chart_kernel_range (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (U : T.base.affineOpens) :
    LinearMap.ker (((algebraUnderlyingFunctor T.base).map
      (originalLawProjection P valid atlas hA T)).val.app (op U.1)).hom =
      LinearMap.range ((originalResidualInclusion P valid atlas hA T).val.app (op U.1)).hom := by
  let q := originalResidualChartMap P valid atlas hA T c d hc hd
  haveI : Epi q := originalResidualChartMap_epi P valid atlas hA T c d hc hd
  exact kernel_range_of_chart_coordinates _ ((originalResidualModule_properties P valid atlas hA).1 T)
    _ _ _ (chartSource_quasiCoherent P valid atlas hA T c d) q
    (chartInclusionToAmbient P valid atlas hA T c d) (originalResidualInclusion P valid atlas hA T)
    (originalResidualChartMap_inclusion P valid atlas hA T c d hc hd)
    (originalLawProjection P valid atlas hA T) U _ (atlasPieceIdeal P valid atlas hA T c d U)
    (chartAmbientRingEquiv P valid atlas hA T U) (chartSourceAffineEquiv P valid atlas hA T c d U).toEquiv
    (chart_inclusion_readout P valid atlas hA T c d U)
    (originalLawImageIdeal_eq_chartImageIdeal P valid atlas hA T c d hc hd U)

/-- Local API for `originalResidualCokernel_isIso`, combining affine
projection surjectivity and full-source exactness on the supplied valid Law chart. -/
private theorem chart_cokernel_isIso (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    IsIso (cokernel.desc (originalResidualInclusion P valid atlas hA T)
      ((algebraUnderlyingFunctor T.base).map (originalLawProjection P valid atlas hA T))
      (originalResidualInclusion_projection P valid atlas hA T)) := by
  apply cokernelDesc_isIso_of_affine_exact _ _ _
    ((originalResidualModule_properties P valid atlas hA).1 T)
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf_quasiCoherent
  · intro U
    exact originalLawProjection_affine_surjective P valid atlas hA T U
  · intro U
    exact chart_kernel_range P valid atlas hA T c d hc hd U

/-- The actual Law projection is the native module cokernel of the full original residual source. -/
theorem originalResidualCokernel_isIso (T : CoGrothendieck F) :
    IsIso (cokernel.desc (originalResidualInclusion P valid atlas hA T)
      ((algebraUnderlyingFunctor T.base).map (originalLawProjection P valid atlas hA T))
      (originalResidualInclusion_projection P valid atlas hA T)) := by
  exact family_cokernel_isIso (originalResidualModule P valid atlas hA)
    (algebraModuleOnStack (P.symmetricAlgebra valid atlas hA))
    (algebraModuleOnStack (originalLawAlgebra P valid atlas hA))
    (originalResidualModule_properties P valid atlas hA).1
    (algebraModuleOnStack_quasiCoherent _) (algebraModuleOnStack_quasiCoherent _)
    (originalResidualModule_properties P valid atlas hA).2.1
    (algebraModuleOnStack_isCartesian _ hA.2.1) (algebraModuleOnStack_isCartesian _ hA.2.1)
    (originalResidualInclusion P valid atlas hA)
    (fun S => (algebraUnderlyingFunctor S.base).map (originalLawProjection P valid atlas hA S))
    (originalResidualInclusion_projection P valid atlas hA)
    (fun f => originalResidualInclusion_natural P valid atlas hA f)
    (fun f => originalLawProjection_module_natural P valid atlas hA f)
    T (localCover P atlas hA T) (fun a => (localTest P atlas hA T a).fiber)
    (localArrow P atlas hA T) (localArrow_base P atlas hA T)
    (fun a => chart_cokernel_isIso P valid atlas hA (localTest P atlas hA T a)
      (localChart P valid atlas hA T a) (localLawChart P valid atlas hA T a)
      (localChart_preservesOperations P valid atlas hA T a)
      (localLawChart_preservesInputs P valid atlas hA T a))

/-- On every affine open of every test, the actual Law kernel is exactly the full original source range. -/
theorem mem_originalLawImageIdeal_iff_source (T : CoGrothendieck F) (U : T.base.affineOpens)
    (x : ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U.1)) :
    x ∈ originalLawImageIdeal P valid atlas hA T U.1 ↔
      ∃ y, (originalResidualInclusion P valid atlas hA T).val.app (op U.1) y = x := by
  haveI := originalResidualCokernel_isIso P valid atlas hA T
  exact affine_mem_kernel_iff (originalResidualInclusion P valid atlas hA T)
    ((algebraUnderlyingFunctor T.base).map (originalLawProjection P valid atlas hA T))
    (originalResidualInclusion_projection P valid atlas hA T)
    ((originalResidualModule_properties P valid atlas hA).1 T)
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf_quasiCoherent U x

end SHIGURE.StackQuantities.ResidualSourceKernelSections
