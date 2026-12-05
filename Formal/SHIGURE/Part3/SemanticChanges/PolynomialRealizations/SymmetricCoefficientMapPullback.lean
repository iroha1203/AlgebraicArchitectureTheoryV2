import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientNaturalEquivalence

/-! # Linear precomposition of actual bounded polynomial operations

Implementation notes: contravariance is carried by the actual input dual,
then each symmetric degree, the bounded sum and the output tensor. The
existing coefficient classification supplies degree preservation after the
whole natural map has been identified on every original test scheme.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent MinimalScheme

variable {X Y : Scheme.{u}}

/-- The actual homogeneous dual comparison is natural in every input-module map. -/
theorem symmetricDualDegreePullbackIso_naturality (f : Y ⟶ X) {E E' : X.Modules}
    (p : E' ⟶ E) (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (n : ℕ) :
    (Scheme.Modules.pullback f).map (symmetricDegreeSheafMap (dualMap p) n) ≫
        (symmetricDualDegreePullbackIso f E' hE' n).hom =
      (symmetricDualDegreePullbackIso f E hE n).hom ≫
        symmetricDegreeSheafMap (dualMap ((Scheme.Modules.pullback f).map p)) n := by
  change (Scheme.Modules.pullback f).map (symmetricDegreeSheafMap (dualMap p) n) ≫
      (symmetricDegreePullbackMap f (dualModule E') n ≫
        symmetricDegreeSheafMap (dualModulePullbackIso f E' hE').hom n) =
    (symmetricDegreePullbackMap f (dualModule E) n ≫
      symmetricDegreeSheafMap (dualModulePullbackIso f E hE).hom n) ≫ _
  rw [← CategoryTheory.Category.assoc, coefficient_degreePullback_naturality, CategoryTheory.Category.assoc,
    ← symmetricDegreeSheafMap_comp, dualModulePullbackIso_naturality,
    symmetricDegreeSheafMap_comp, CategoryTheory.Category.assoc]

/-- The actual bounded-dual pullback comparison is natural in arbitrary linear inputs. -/
theorem boundedSymmetricDualSheafPullbackIso_naturality (f : Y ⟶ X) {E E' : X.Modules}
    (p : E' ⟶ E) (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (d : ℕ) :
    (Scheme.Modules.pullback f).map (boundedDualSheafMap p d) ≫
        (boundedSymmetricDualSheafPullbackIso f E' hE' d).hom =
      (boundedSymmetricDualSheafPullbackIso f E hE d).hom ≫
        boundedDualSheafMap ((Scheme.Modules.pullback f).map p) d := by
  let G := Scheme.Modules.pullback f
  let A := fun i : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) i.down.val
  apply (cancel_epi (sigmaComparison G A)).mp
  apply Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
  change G.map (symmetricDegreeBoundedInclusion E d i.down) ≫
      G.map (boundedDualSheafMap p d) ≫
      (boundedSymmetricDualSheafPullbackIso f E' hE' d).hom =
    G.map (symmetricDegreeBoundedInclusion E d i.down) ≫
      (boundedSymmetricDualSheafPullbackIso f E hE d).hom ≫
      boundedDualSheafMap (G.map p) d
  rw [← G.map_comp_assoc, boundedDualSheafMap_inclusion, G.map_comp,
    CategoryTheory.Category.assoc, boundedSymmetricDualSheafPullbackIso_inclusion,
    reassoc_of% (boundedSymmetricDualSheafPullbackIso_inclusion f E hE d i.down),
    boundedDualSheafMap_inclusion]
  simpa only [CategoryTheory.Category.assoc] using congrArg
    (fun a => a ≫ symmetricDegreeBoundedInclusion (G.obj E') d i.down)
      (symmetricDualDegreePullbackIso_naturality f p hE hE' i.down.val)

/-- Coefficient pullback is contravariant in actual inputs and covariant in actual outputs. -/
theorem symmetricCoefficientPullbackIso_naturality (f : Y ⟶ X)
    {E E' F F' : X.Modules} (p : E' ⟶ E) (v : F ⟶ F')
    (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ) :
    (Scheme.Modules.pullback f).map (tensorModuleMap v (boundedDualSheafMap p d)) ≫
        (symmetricCoefficientPullbackIso f E' F' hE' hF' d).hom =
      (symmetricCoefficientPullbackIso f E F hE hF d).hom ≫
        tensorModuleMap ((Scheme.Modules.pullback f).map v)
          (boundedDualSheafMap ((Scheme.Modules.pullback f).map p) d) := by
  let G := Scheme.Modules.pullback f
  change G.map (tensorModuleMap v (boundedDualSheafMap p d)) ≫
      (pullbackTensorMap f F' (boundedSymmetricDualSheaf E' d) ≫
        tensorModuleMap (𝟙 (G.obj F')) (boundedSymmetricDualSheafPullbackIso f E' hE' d).hom) =
    (pullbackTensorMap f F (boundedSymmetricDualSheaf E d) ≫
      tensorModuleMap (𝟙 (G.obj F)) (boundedSymmetricDualSheafPullbackIso f E hE d).hom) ≫ _
  rw [← CategoryTheory.Category.assoc, pullbackTensorMap_naturality, CategoryTheory.Category.assoc,
    ← tensorModuleMap_comp, CategoryTheory.Category.comp_id,
    boundedSymmetricDualSheafPullbackIso_naturality f p hE hE' d]
  simp only [CategoryTheory.Category.assoc, ← tensorModuleMap_comp]
  exact congrArg
    (fun z : G.obj F ⟶ G.obj F' =>
      pullbackTensorMap f F (boundedSymmetricDualSheaf E d) ≫
        tensorModuleMap z ((boundedSymmetricDualSheafPullbackIso f E hE d).hom ≫
          boundedDualSheafMap (G.map p) d))
    (CategoryTheory.Category.id_comp (G.map v)).symm

/-- The coefficient comparison retains the fixed output when only the input is precomposed. -/
theorem symmetricCoefficientPullbackIso_precomp (f : Y ⟶ X) {E E' F : X.Modules}
    (p : E' ⟶ E) (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (Scheme.Modules.pullback f).map (tensorModuleMap (𝟙 F) (boundedDualSheafMap p d)) ≫
        (symmetricCoefficientPullbackIso f E' F hE' hF d).hom =
      (symmetricCoefficientPullbackIso f E F hE hF d).hom ≫
        tensorModuleMap (𝟙 ((Scheme.Modules.pullback f).obj F))
          (boundedDualSheafMap ((Scheme.Modules.pullback f).map p) d) := by
  simpa only [CategoryTheory.Functor.map_id] using
    symmetricCoefficientPullbackIso_naturality f p (𝟙 F) hE hE' hF hF d

/-- The existing unit-Hom equivalence makes section postcomposition an actual module morphism. -/
private theorem sectionHom_postcomp (C D : X.Modules) (k : C ⟶ D)
    (c : C.val.obj (op ⊤)) :
    (D.unitHomEquiv.trans (moduleSectionsTopEquiv D)).symm (k.val.app (op ⊤) c) =
      (C.unitHomEquiv.trans (moduleSectionsTopEquiv C)).symm c ≫ k := by
  apply (D.unitHomEquiv.trans (moduleSectionsTopEquiv D)).injective
  rw [Equiv.apply_symm_apply]
  change k.val.app (op ⊤) c = k.val.app (op ⊤)
    ((C.unitHomEquiv.trans (moduleSectionsTopEquiv C))
      ((C.unitHomEquiv.trans (moduleSectionsTopEquiv C)).symm c))
  rw [Equiv.apply_symm_apply]

/-- Pulling a precomposed actual global coefficient gives the precomposed original coefficient point. -/
theorem symmetricCoefficientPointPullback_precomp {E E' F : X.Modules}
    (p : E' ⟶ E) (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    {T : Scheme.{u}} (g : T ⟶ X) :
    symmetricCoefficientPointPullback E' F hE' hF d
        ((tensorModuleMap (𝟙 F) (boundedDualSheafMap p d)).val.app (op ⊤) c) g =
      symmetricCoefficientPointPullback E F hE hF d c g ≫
        tensorModuleMap (𝟙 ((Scheme.Modules.pullback g).obj F))
          (boundedDualSheafMap ((Scheme.Modules.pullback g).map p) d) := by
  change (RealizationFamilies.unitModulePullbackIso g).inv ≫
      (Scheme.Modules.pullback g).map
        (((symmetricCoefficientSheaf E' F d).unitHomEquiv.trans
          (moduleSectionsTopEquiv (symmetricCoefficientSheaf E' F d))).symm
            ((tensorModuleMap (𝟙 F) (boundedDualSheafMap p d)).val.app (op ⊤) c)) ≫
        (symmetricCoefficientPullbackIso g E' F hE' hF d).hom = _
  let C := symmetricCoefficientSheaf E F d
  let D := symmetricCoefficientSheaf E' F d
  let K := tensorModuleMap (𝟙 F) (boundedDualSheafMap p d)
  let a : unitModule X ⟶ C := (C.unitHomEquiv.trans (moduleSectionsTopEquiv C)).symm c
  let G := Scheme.Modules.pullback g
  let u := RealizationFamilies.unitModulePullbackIso g
  let beta := symmetricCoefficientPullbackIso g E F hE hF d
  let beta' := symmetricCoefficientPullbackIso g E' F hE' hF d
  let K' := tensorModuleMap (𝟙 (G.obj F)) (boundedDualSheafMap (G.map p) d)
  have hs := sectionHom_postcomp C D K c
  have hs' := congrArg (fun z : unitModule X ⟶ D => u.inv ≫ G.map z ≫ beta'.hom) hs
  have hn := symmetricCoefficientPullbackIso_precomp g p hE hE' hF d
  calc
    _ = u.inv ≫ G.map (a ≫ K) ≫ beta'.hom := hs'
    _ = u.inv ≫ G.map a ≫ (G.map K ≫ beta'.hom) := by
      rw [G.map_comp]
      simp only [CategoryTheory.Category.assoc]
    _ = u.inv ≫ G.map a ≫ (beta.hom ≫ K') :=
      congrArg (fun z => u.inv ≫ G.map a ≫ z) hn
    _ = _ := by
      change u.inv ≫ G.map a ≫ (beta.hom ≫ K') =
        (u.inv ≫ G.map a ≫ beta.hom) ≫ K'
      simp only [CategoryTheory.Category.assoc]

/-- Linear precomposition agrees on every actual test with transport of its original global coefficient. -/
theorem symmetricCoefficientSectionNaturalMap_precomp {E E' F : X.Modules}
    (p : E' ⟶ E) (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    symmetricCoefficientSectionNaturalMap E' F hE' hF d
        ((tensorModuleMap (𝟙 F) (boundedDualSheafMap p d)).val.app (op ⊤) c) =
      (SheafNaturalMap.ofModuleHom p).comp
        (symmetricCoefficientSectionNaturalMap E F hE hF d c) := by
  apply SheafNaturalMap.ext
  intro T g x
  change symmetricCoefficientPointPullback E' F hE' hF d _ g ≫
      coefficientEvaluationMap _ _ d x =
    symmetricCoefficientPointPullback E F hE hF d c g ≫
      coefficientEvaluationMap _ _ d (x ≫ (Scheme.Modules.pullback g).map p)
  rw [symmetricCoefficientPointPullback_precomp, CategoryTheory.Category.assoc,
    coefficientEvaluationMap_naturality, CategoryTheory.Category.comp_id]

/-- Independent bounded polynomial operations retain their degree under actual linear precomposition. -/
theorem HasSheafDegreeLE.precomp {E E' F : X.Modules}
    (p : E' ⟶ E) (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ) {η : SheafNaturalMap E F}
    (hη : HasSheafDegreeLE E F d η) :
    HasSheafDegreeLE E' F d ((SheafNaturalMap.ofModuleHom p).comp η) := by
  let c := (symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm ⟨η, hη⟩
  have hr : symmetricCoefficientSectionNaturalMap E F hE hF d c = η :=
    congrArg Subtype.val ((symmetricCoefficientSheafNaturalEquiv E F hE hF d).apply_symm_apply ⟨η, hη⟩)
  rw [← hr, ← symmetricCoefficientSectionNaturalMap_precomp p hE hE' hF d c]
  exact symmetricCoefficientSectionNaturalMap_degreeLE E' F hE' hF d _

/-- Arbitrary linear input/output transport of a global coefficient retains its actual pulled-back point. -/
theorem symmetricCoefficientPointPullback_linearTransport {E E' F F' : X.Modules}
    (q : E' ⟶ E) (v : F ⟶ F')
    (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    {T : Scheme.{u}} (g : T ⟶ X) :
    symmetricCoefficientPointPullback E' F' hE' hF' d
        ((tensorModuleMap v (boundedDualSheafMap q d)).val.app (op ⊤) c) g =
      symmetricCoefficientPointPullback E F hE hF d c g ≫
        tensorModuleMap ((Scheme.Modules.pullback g).map v)
          (boundedDualSheafMap ((Scheme.Modules.pullback g).map q) d) := by
  let C := symmetricCoefficientSheaf E F d
  let D := symmetricCoefficientSheaf E' F' d
  let K := tensorModuleMap v (boundedDualSheafMap q d)
  let a : unitModule X ⟶ C := (C.unitHomEquiv.trans (moduleSectionsTopEquiv C)).symm c
  let G := Scheme.Modules.pullback g
  let u := RealizationFamilies.unitModulePullbackIso g
  let beta := symmetricCoefficientPullbackIso g E F hE hF d
  let beta' := symmetricCoefficientPullbackIso g E' F' hE' hF' d
  let K' := tensorModuleMap (G.map v) (boundedDualSheafMap (G.map q) d)
  have hs := sectionHom_postcomp C D K c
  have hs' := congrArg (fun z : unitModule X ⟶ D => u.inv ≫ G.map z ≫ beta'.hom) hs
  have hn := symmetricCoefficientPullbackIso_naturality g q v hE hE' hF hF' d
  calc
    _ = u.inv ≫ G.map (a ≫ K) ≫ beta'.hom := hs'
    _ = u.inv ≫ G.map a ≫ (G.map K ≫ beta'.hom) := by
      rw [G.map_comp]
      simp only [CategoryTheory.Category.assoc]
    _ = u.inv ≫ G.map a ≫ (beta.hom ≫ K') :=
      congrArg (fun z => u.inv ≫ G.map a ≫ z) hn
    _ = _ := by
      change u.inv ≫ G.map a ≫ (beta.hom ≫ K') =
        (u.inv ≫ G.map a ≫ beta.hom) ≫ K'
      simp only [CategoryTheory.Category.assoc]

/-- A global coefficient's linear transport equals input precomposition and output postcomposition
on every original test scheme; no invertibility of either linear map is required. -/
theorem symmetricCoefficientSectionNaturalMap_linearTransport {E E' F F' : X.Modules}
    (q : E' ⟶ E) (v : F ⟶ F')
    (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    symmetricCoefficientSectionNaturalMap E' F' hE' hF' d
        ((tensorModuleMap v (boundedDualSheafMap q d)).val.app (op ⊤) c) =
      ((SheafNaturalMap.ofModuleHom q).comp
        (symmetricCoefficientSectionNaturalMap E F hE hF d c)).comp
          (SheafNaturalMap.ofModuleHom v) := by
  apply SheafNaturalMap.ext
  intro T g x
  let G := Scheme.Modules.pullback g
  let a := symmetricCoefficientPointPullback E F hE hF d c g
  let K := tensorModuleMap (G.map v) (boundedDualSheafMap (G.map q) d)
  have hp := symmetricCoefficientPointPullback_linearTransport q v hE hE' hF hF' d c g
  have he := coefficientEvaluationMap_naturality (G.map q) (G.map v) d x
  change symmetricCoefficientPointPullback E' F' hE' hF' d _ g ≫
      coefficientEvaluationMap _ _ d x =
    (a ≫ coefficientEvaluationMap _ _ d (x ≫ G.map q)) ≫ G.map v
  calc
    _ = (a ≫ K) ≫ coefficientEvaluationMap _ _ d x :=
      congrArg (fun z : unitModule T ⟶ symmetricCoefficientSheaf (G.obj E') (G.obj F') d =>
        z ≫ coefficientEvaluationMap (G.obj E') (G.obj F') d x) hp
    _ = a ≫ (coefficientEvaluationMap _ _ d (x ≫ G.map q) ≫ G.map v) :=
      (CategoryTheory.Category.assoc a K _).trans (congrArg (fun z => a ≫ z) he)
    _ = _ := (CategoryTheory.Category.assoc a _ _).symm

/-- Pure output postcomposition is the identity-input specialization of the whole transport theorem. -/
theorem symmetricCoefficientSectionNaturalMap_postcomp {E F F' : X.Modules}
    (v : F ⟶ F') (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    symmetricCoefficientSectionNaturalMap E F' hE hF' d
        ((tensorModuleMap v (𝟙 (boundedSymmetricDualSheaf E d))).val.app (op ⊤) c) =
      (symmetricCoefficientSectionNaturalMap E F hE hF d c).comp
        (SheafNaturalMap.ofModuleHom v) := by
  simpa only [boundedDualSheafMap_id, SheafNaturalMap.ofModuleHom_id] using
    symmetricCoefficientSectionNaturalMap_linearTransport (𝟙 E) v hE hE hF hF' d c

/-- The independent generic degree bound is preserved by arbitrary linear input/output transport. -/
theorem HasSheafDegreeLE.linearTransport {E E' F F' : X.Modules}
    (q : E' ⟶ E) (v : F ⟶ F')
    (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ)
    {η : SheafNaturalMap E F} (hη : HasSheafDegreeLE E F d η) :
    HasSheafDegreeLE E' F' d
      (((SheafNaturalMap.ofModuleHom q).comp η).comp (SheafNaturalMap.ofModuleHom v)) := by
  let c := (symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm ⟨η, hη⟩
  have hr : symmetricCoefficientSectionNaturalMap E F hE hF d c = η :=
    congrArg Subtype.val ((symmetricCoefficientSheafNaturalEquiv E F hE hF d).apply_symm_apply ⟨η, hη⟩)
  rw [← hr, ← symmetricCoefficientSectionNaturalMap_linearTransport q v hE hE' hF hF' d c]
  exact symmetricCoefficientSectionNaturalMap_degreeLE E' F' hE' hF' d _

/-- In particular, an arbitrary actual linear output map preserves the independent degree bound. -/
theorem HasSheafDegreeLE.postcomp {E F F' : X.Modules}
    (v : F ⟶ F') (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ)
    {η : SheafNaturalMap E F} (hη : HasSheafDegreeLE E F d η) :
    HasSheafDegreeLE E F' d (η.comp (SheafNaturalMap.ofModuleHom v)) := by
  simpa only [SheafNaturalMap.ofModuleHom_id] using
    hη.linearTransport (𝟙 E) v hE hE hF hF' d

/-- Over an affine base, all its coefficient algebras detect independent operations on every test.
The original test scheme may be nonaffine; its own affine charts supply the detection. -/
theorem SheafNaturalMap.ext_affine_base_tests [IsAffine X] {E F : X.Modules}
    {a b : SheafNaturalMap E F}
    (h : ∀ (S : Type u) [CommRing S] [Algebra Γ(X, ⊤) S]
      (x : ModulePoint E (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)),
      a.app (Spec (.of S)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S) x =
        b.app (Spec (.of S)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S) x) :
    a = b := by
  apply SheafNaturalMap.ext
  intro T g x
  apply modulePoint_eq_of_affine_pullbacks g F
  intro V
  rw [a.naturality, b.naturality]
  let S := Γ(T, V.1)
  have inside : V.1 ≤ g ⁻¹ᵁ (⊤ : X.Opens) := by simp
  letI : Algebra Γ(X, ⊤) S := (g.appLE ⊤ V.1 inside).hom.toAlgebra
  have same : sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S =
      V.property.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top X) V.property inside
  have hh := h S
  rw [same] at hh
  exact hh (modulePointPullback g V.property.fromSpec E x)

end SHIGURE.PolynomialRealizations
