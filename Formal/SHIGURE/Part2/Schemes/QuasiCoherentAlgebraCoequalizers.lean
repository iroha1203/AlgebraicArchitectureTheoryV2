import Formal.SHIGURE.Part2.Schemes.AlgebraModulePullback
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Coequalizers of actual quasi-coherent algebra sheaves

On the affine site, coequalizers are constructed pointwise. Extension
of scalars and evaluation preserve them, so the original localization
comparisons remain invertible. The resulting affine-site algebra is
then reconstructed as an actual quasi-coherent sheaf algebra. This
supplies the quotient-algebra closure used in Theorem 6.10 (AC-12).
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u

/-- A whiskered adjunction takes mates componentwise. -/
private theorem coeqWhiskerMate_app
    {M C D : Type*} [Category M] [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (F : M ⥤ C) (G : M ⥤ D) (a : F ⟶ G ⋙ R) (i : M) :
    (((adj.whiskerRight M).homEquiv F G).symm a).app i =
      (adj.homEquiv (F.obj i) (G.obj i)).symm (a.app i) := by
  change L.map (a.app i) ≫ (𝟙 _ ≫ adj.counit.app (G.obj i) ≫ 𝟙 _) =
    L.map (a.app i) ≫ adj.counit.app (G.obj i)
  simp only [Category.id_comp, Category.comp_id]

section Presheaf

variable {I C : Type*} [Category I] [Category C] [HasFiniteColimits C]
  (R : I ⥤ C)

/-- Scalar extension of the sections at the source of a restriction. -/
private def coeqSourceEvaluation {i j : I} (r : i ⟶ j) :
    Under R ⥤ Under (R.obj j) :=
  Under.post ((evaluation I C).obj i) ⋙ Under.pushout (R.map r)

/-- The actual target sections of a restriction. -/
private def coeqTargetEvaluation (j : I) : Under R ⥤ Under (R.obj j) :=
  Under.post ((evaluation I C).obj j)

/-- The original presheaf restriction induces its canonical scalar
extension comparison by the actual pushout adjunction. -/
private def coeqSectionComparison {i j : I} (r : i ⟶ j) :
    coeqSourceEvaluation R r ⟶ coeqTargetEvaluation R j :=
  (((Under.mapPushoutAdj (R.map r)).whiskerRight (Under R)).homEquiv
    (Under.post ((evaluation I C).obj i))
    (Under.post ((evaluation I C).obj j))).symm
      (Under.postMap ((evaluation I C).map r))

/-- The comparison is the original canonical map out of the actual pushout. -/
private theorem coeqSectionComparison_right {i j : I} (r : i ⟶ j) (A : Under R) :
    ((coeqSectionComparison R r).app A).right =
      pushout.desc (A.right.map r) (A.hom.app j) (A.hom.naturality r).symm := by
  unfold coeqSectionComparison
  rw [coeqWhiskerMate_app]
  unfold Under.mapPushoutAdj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The original cocartesian restriction square makes its canonical
scalar-extension comparison invertible. -/
private theorem coeqSectionComparison_isIso {i j : I} (r : i ⟶ j) (A : Under R)
    (hA : A.hom.Coequifibered) : IsIso ((coeqSectionComparison R r).app A) := by
  let s := (hA r).flip
  have eq : ((coeqSectionComparison R r).app A).right = s.isoPushout.inv := by
    rw [coeqSectionComparison_right]
    apply pushout.hom_ext
    · rw [pushout.inl_desc, s.inl_isoPushout_inv]
      rfl
    · rw [pushout.inr_desc, s.inr_isoPushout_inv]
  haveI hRight : IsIso ((coeqSectionComparison R r).app A).right := by rw [eq]; infer_instance
  haveI : IsIso ((Under.forget (R.obj j)).map ((coeqSectionComparison R r).app A)) := by
    simpa only [Under.forget_map] using hRight
  exact isIso_of_reflects_iso _ (Under.forget (R.obj j))

/-- Colimits of the two original cocartesian presheaf algebras retain
all original cocartesian restriction squares. -/
private theorem coequifibered_coequalizer
    {A B : Under R} (f g : A ⟶ B) [HasCoequalizer f g]
    (hA : A.hom.Coequifibered) (hB : B.hom.Coequifibered) :
    (coequalizer f g).hom.Coequifibered := by
  intro i j r
  let a := coeqSectionComparison R r
  haveI : IsIso (a.app A) := coeqSectionComparison_isIso R r A hA
  haveI : IsIso (a.app B) := coeqSectionComparison_isIso R r B hB
  haveI : ∀ k, IsIso ((Functor.whiskerLeft (parallelPair f g) a).app k) := by
    intro k
    cases k
    · change IsIso (a.app A)
      infer_instance
    · change IsIso (a.app B)
      infer_instance
  haveI : IsIso (Functor.whiskerLeft (parallelPair f g) a) :=
    NatIso.isIso_of_isIso_app _
  haveI : PreservesColimitsOfShape WalkingParallelPair (coeqSourceEvaluation R r) := by
    dsimp only [coeqSourceEvaluation]
    infer_instance
  haveI : PreservesColimitsOfShape WalkingParallelPair (coeqTargetEvaluation R j) := by
    dsimp only [coeqTargetEvaluation]
    infer_instance
  haveI : IsIso (a.app (coequalizer f g)) :=
    isIso_app_coconePt_of_preservesColimit (parallelPair f g) a
      (colimit.cocone _) (colimit.isColimit _)
  haveI : IsIso ((coeqSectionComparison R r).app (coequalizer f g)) :=
    inferInstanceAs (IsIso (a.app (coequalizer f g)))
  haveI : IsIso ((coeqSectionComparison R r).app (coequalizer f g)).right := by
    simpa only [Under.forget_map] using
      (Under.forget (R.obj j)).map_isIso ((coeqSectionComparison R r).app (coequalizer f g))
  let e := asIso ((coeqSectionComparison R r).app (coequalizer f g)).right
  apply IsPushout.flip
  apply IsPushout.of_iso_pushout
    ⟨(coequalizer f g).hom.naturality r |>.symm⟩ e.symm
  · apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
    change (coequalizer f g).right.map r = pushout.inl _ _ ≫
      ((coeqSectionComparison R r).app (coequalizer f g)).right
    rw [coeqSectionComparison_right, pushout.inl_desc]
  · apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
    change (coequalizer f g).hom.app j = pushout.inr _ _ ≫
      ((coeqSectionComparison R r).app (coequalizer f g)).right
    rw [coeqSectionComparison_right, pushout.inr_desc]

end Presheaf


/-- A pointwise coequalizer in the essential image of a fully faithful
functor proves preservation of this original coequalizer diagram. -/
private theorem coeqPreservationOfImage
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.Full] [F.Faithful]
    {A B : C} (f g : A ⟶ B) [HasCoequalizer (F.map f) (F.map g)]
    (P : C) (e : F.obj P ≅ coequalizer (F.map f) (F.map g)) :
    PreservesColimit (parallelPair f g) F := by
  let pi : B ⟶ P := F.preimage (coequalizer.π (F.map f) (F.map g) ≫ e.inv)
  have w : f ≫ pi = g ≫ pi := by
    apply F.map_injective
    simpa only [CategoryTheory.Functor.map_comp, pi, CategoryTheory.Functor.map_preimage,
      ← Category.assoc] using congrArg (· ≫ e.inv) (coequalizer.condition (F.map f) (F.map g))
  have hp : IsColimit (Cofork.ofπ (F.map pi)
      (by simp only [← CategoryTheory.Functor.map_comp, w]) :
      Cofork (F.map f) (F.map g)) :=
    (coequalizerIsCoequalizer (F.map f) (F.map g)).ofIsoColimit
      (Cofork.ext e.symm (by simp [pi]))
  have h := isColimitOfIsColimitCoforkMap F w hp
  exact preservesColimit_of_preserves_colimit_cocone h
    ((isColimitMapCoconeCoforkEquiv F w).symm hp)

/-- Restriction to the affine site retains actual sheaf algebras and all maps. -/
private def coeqAffineRestriction (X : Scheme.{u}) :
    Under X.sheaf ⥤ Under ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf) :=
  Under.post ((Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := CommRingCat.{u})).inverse ⋙
    sheafToPresheaf (Scheme.AffineZariskiSite.grothendieckTopology X) CommRingCat.{u})

/-- The explicit site equivalence and the sheaf inclusion retain all algebra maps. -/
private def coeqAffineRestriction_fullyFaithful (X : Scheme.{u}) :
    (coeqAffineRestriction X).FullyFaithful := by
  let E := Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := CommRingCat.{u})
  let V := sheafToPresheaf (Scheme.AffineZariskiSite.grothendieckTopology X) CommRingCat.{u}
  exact Functor.FullyFaithful.under X.sheaf (E.inverse ⋙ V)
    (E.fullyFaithfulInverse.comp (Functor.FullyFaithful.ofFullyFaithful V))

/-- Fullness is supplied by the actual affine-site restriction comparison. -/
private instance coeqAffineRestriction_full (X : Scheme.{u}) : (coeqAffineRestriction X).Full :=
  (coeqAffineRestriction_fullyFaithful X).full

/-- Faithfulness is supplied by the actual affine-site restriction comparison. -/
private instance coeqAffineRestriction_faithful (X : Scheme.{u}) :
    (coeqAffineRestriction X).Faithful := (coeqAffineRestriction_fullyFaithful X).faithful

/-- The actual relative spectrum recovers its original presheaf
algebra on the affine site. -/
private def coeqAffineRestriction_modelIso {X : Scheme.{u}} (C : QuasiCoherentAlgebra X) :
    (coeqAffineRestriction X).obj C.algebraSheaf ≅ Under.mk C.algebra :=
  (Under.post (sheafToPresheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      CommRingCat.{u})).mapIso C.affineAlgebraSheafIso

/-- A quasi-coherent input retains every original affine localization square. -/
private theorem coeqAffineRestriction_coequifibered {X : Scheme.{u}} (A : Under X.sheaf)
    (qcA : IsQuasiCoherentSheafAlgebra A) :
    ((coeqAffineRestriction X).obj A).hom.Coequifibered :=
  (QuasiCoherentAlgebra.ofSheaf A qcA).coequifibered

/-- The original pointwise coequalizer has actual localization rings
and hence defines an actual relative-spectrum algebra. -/
private def coeqAffineModel {X : Scheme.{u}} {A B : Under X.sheaf} (f g : A ⟶ B)
    (qcA : IsQuasiCoherentSheafAlgebra A) (qcB : IsQuasiCoherentSheafAlgebra B) :
    QuasiCoherentAlgebra X where
  sections := (coequalizer ((coeqAffineRestriction X).map f) ((coeqAffineRestriction X).map g)).right
  algebra := (coequalizer ((coeqAffineRestriction X).map f) ((coeqAffineRestriction X).map g)).hom
  localization := Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway.mp
    (coequifibered_coequalizer _ ((coeqAffineRestriction X).map f) ((coeqAffineRestriction X).map g)
      (coeqAffineRestriction_coequifibered A qcA) (coeqAffineRestriction_coequifibered B qcB))

/-- The constructed model has the original pointwise coequalizer as
its actual affine-site presheaf algebra. -/
private def coeqAffineModel_iso {X : Scheme.{u}} {A B : Under X.sheaf} (f g : A ⟶ B)
    (qcA : IsQuasiCoherentSheafAlgebra A) (qcB : IsQuasiCoherentSheafAlgebra B) :
    (coeqAffineRestriction X).obj (coeqAffineModel f g qcA qcB).algebraSheaf ≅
      coequalizer ((coeqAffineRestriction X).map f) ((coeqAffineRestriction X).map g) :=
  coeqAffineRestriction_modelIso (coeqAffineModel f g qcA qcB) ≪≫
    Under.isoMk (Iso.refl _) (Category.comp_id _)

/-- Affine restriction preserves the coequalizer of these actual
quasi-coherent inputs, as a derived property of its constructed model. -/
private theorem coeqAffineRestriction_preserves {X : Scheme.{u}} {A B : Under X.sheaf}
    (f g : A ⟶ B) (qcA : IsQuasiCoherentSheafAlgebra A) (qcB : IsQuasiCoherentSheafAlgebra B) :
    PreservesColimit (parallelPair f g) (coeqAffineRestriction X) :=
  coeqPreservationOfImage (coeqAffineRestriction X) f g (coeqAffineModel f g qcA qcB).algebraSheaf
    (coeqAffineModel_iso f g qcA qcB)

/-- Actual coequalizers of quasi-coherent algebra sheaves are
quasi-coherent, independently of the chosen coequalizer instance. -/
theorem isQuasiCoherentSheafAlgebra_coequalizer
    {X : Scheme.{u}} {A B : Under X.sheaf} (f g : A ⟶ B) [HasCoequalizer f g]
    (qcA : IsQuasiCoherentSheafAlgebra A) (qcB : IsQuasiCoherentSheafAlgebra B) :
    IsQuasiCoherentSheafAlgebra (coequalizer f g) := by
  let F := coeqAffineRestriction X
  let C := coeqAffineModel f g qcA qcB
  letI : PreservesColimit (parallelPair f g) F := coeqAffineRestriction_preserves f g qcA qcB
  let e := (coeqAffineModel_iso f g qcA qcB) ≪≫ PreservesCoequalizer.iso F f g
  let iso := (Functor.FullyFaithful.ofFullyFaithful F).preimageIso e
  exact IsQuasiCoherentModule.ofIso ((algebraUnderlyingFunctor X).mapIso iso)
    C.algebraSheaf_quasiCoherent


/-- A ring coequalizer carries its original scalar action and is a
coequalizer in the under category with the original structure maps. -/
private theorem coeqUnderForget_preserves
    {C : Type*} [Category C] {R : C} {A B : Under R} (f g : A ⟶ B)
    [HasCoequalizer f.right g.right] :
    PreservesColimit (parallelPair f g) (Under.forget R) := by
  let P : Under R := Under.mk (B.hom ≫ coequalizer.π f.right g.right)
  let pi : B ⟶ P := Under.homMk (coequalizer.π f.right g.right) rfl
  have w : f ≫ pi = g ≫ pi := by
    apply Under.UnderMorphism.ext
    exact coequalizer.condition f.right g.right
  let c := Cofork.ofπ pi w
  have hc : IsColimit c := by
    refine Cofork.IsColimit.mk c (fun s => Under.homMk
      (coequalizer.desc s.π.right (congrArg (fun q => q.right) s.condition)) ?_) ?_ ?_
    · change (B.hom ≫ coequalizer.π f.right g.right) ≫ _ = s.pt.hom
      rw [Category.assoc, coequalizer.π_desc]
      exact Under.w s.π
    · intro s
      apply Under.UnderMorphism.ext
      exact coequalizer.π_desc _ _
    · intro s m hm
      apply Under.UnderMorphism.ext
      apply coequalizer.hom_ext
      change coequalizer.π f.right g.right ≫ m.right =
        coequalizer.π f.right g.right ≫
          coequalizer.desc s.π.right (congrArg (fun q => q.right) s.condition)
      rw [coequalizer.π_desc]
      exact congrArg (fun q => q.right) hm
  have hp : IsColimit ((Under.forget R).mapCocone c) :=
    (isColimitMapCoconeCoforkEquiv (Under.forget R) w).symm
      (coequalizerIsCoequalizer f.right g.right)
  exact preservesColimit_of_preserves_colimit_cocone hc hp

/-- Forgetting the under structure preserves these connected colimits,
proved from the actual original coequalizer universal property. -/
private theorem coeqUnderForget_preservesShape
    {C : Type*} [Category C] [HasFiniteColimits C] (R : C) :
    PreservesColimitsOfShape WalkingParallelPair (Under.forget R) where
  preservesColimit {K} := by
    letI := coeqUnderForget_preserves
      (K.map WalkingParallelPairHom.left) (K.map WalkingParallelPairHom.right)
    exact preservesColimit_of_iso_diagram (Under.forget R) (diagramIsoParallelPair K).symm

/-- Evaluation of the original affine sections as an actual ring. -/
private def coeqAffineRingEvaluation (X : Scheme.{u}) (U : X.affineOpens) :
    Under X.sheaf ⥤ CommRingCat.{u} :=
  coeqAffineRestriction X ⋙
    Under.post ((evaluation X.AffineZariskiSiteᵒᵖ CommRingCat.{u}).obj (op ⟨U.1,U.2⟩)) ⋙
    Under.forget (X.presheaf.obj (op U.1))

/-- Quasi-coherent inputs make the original affine sections evaluation
preserve this actual algebra coequalizer. -/
private theorem coeqAffineRingEvaluation_preserves
    {X : Scheme.{u}} {A B : Under X.sheaf} (f g : A ⟶ B)
    (qcA : IsQuasiCoherentSheafAlgebra A) (qcB : IsQuasiCoherentSheafAlgebra B)
    (U : X.affineOpens) :
    PreservesColimit (parallelPair f g) (coeqAffineRingEvaluation X U) := by
  letI := coeqAffineRestriction_preserves f g qcA qcB
  letI := coeqUnderForget_preservesShape (X.presheaf.obj (op U.1))
  unfold coeqAffineRingEvaluation
  infer_instance

/-- Affine sections of the actual chosen coequalizer are the original
ring coequalizer, with quasi-coherence supplying the preservation proof. -/
def coequalizerAffineSectionsIso
    {X : Scheme.{u}} {A B : Under X.sheaf} (f g : A ⟶ B) [HasCoequalizer f g]
    (qcA : IsQuasiCoherentSheafAlgebra A) (qcB : IsQuasiCoherentSheafAlgebra B)
    (U : X.affineOpens) :
    coequalizer (f.right.val.app (op U.1)) (g.right.val.app (op U.1)) ≅
      (coequalizer f g).right.val.obj (op U.1) := by
  letI := coeqAffineRingEvaluation_preserves f g qcA qcB U
  exact PreservesCoequalizer.iso (coeqAffineRingEvaluation X U) f g

/-- The affine section comparison preserves the actual original quotient map. -/
theorem coequalizerAffineSectionsIso_π_hom
    {X : Scheme.{u}} {A B : Under X.sheaf} (f g : A ⟶ B) [HasCoequalizer f g]
    (qcA : IsQuasiCoherentSheafAlgebra A) (qcB : IsQuasiCoherentSheafAlgebra B)
    (U : X.affineOpens) :
    coequalizer.π (f.right.val.app (op U.1)) (g.right.val.app (op U.1)) ≫
        (coequalizerAffineSectionsIso f g qcA qcB U).hom =
      (coequalizer.π f g).right.val.app (op U.1) := by
  letI := coeqAffineRingEvaluation_preserves f g qcA qcB U
  change coequalizer.π _ _ ≫
    (PreservesCoequalizer.iso (coeqAffineRingEvaluation X U) f g).hom = _
  rw [PreservesCoequalizer.iso_hom, ι_comp_coequalizerComparison]
  rfl

end

end SHIGURE.SchemeDescent
