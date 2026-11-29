import Formal.SHIGURE.Part2.StackQuantities.FixedSetQuantitySemantics
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleGlobalSplits
import Formal.SHIGURE.Part2.StackQuantities.SplitFreeModuleAffineLabels
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleGlobalPullback

/-! # Recovering the original fixed-set quantity models

Chart readout follows the actual global-splitting comparison, the original
named free generators, and the original zero-differential cokernel.
-/

noncomputable section
namespace SHIGURE.StackQuantities
open SHIGURE.Quantities AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor

universe u
variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}} {A : SHIGURE.Structure sig}

/-- An equality under the forward module-sheaf isomorphism determines the image under its inverse on every open. -/
private theorem moduleIso_inv_apply {T : Scheme.{u}} {M N : T.Modules}
    (e : M ≅ N) (U : T.Opens) (x : M.val.obj (op U)) (y : N.val.obj (op U))
    (h : e.hom.val.app (op U) x = y) : e.inv.val.app (op U) y = x := by
  rw [← h]
  exact congrArg (fun m : M ⟶ M => m.val.app (op U) x) e.hom_inv_id

/-- Linearizing the chart's set-sheaf map preserves each original named
basis section, by the actual nullary-operation preservation. -/
theorem fixedSetChart_freeMap_basis (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) (hc : c.PreservesOperations)
    (j : L.Quantity) (x : L.Domain j) :
    SheafOfModules.sectionsMap (splitSetFreeModuleMap T.base (c.split j).hom)
      (SheafOfModules.freeSection (R := T.base.ringCatSheaf) x) =
    SheafOfModules.freeSection (R := T.base.ringCatSheaf)
      (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)) := by
  have h := splitSetFreeModuleMap_generator T.base (c.split j).hom x
  erw [fixedSetChart_namedLabel_hom L T c hc j x (op (Over.mk (𝟙 T.base))),
    locallyConstantModuleSection_const] at h
  exact h

/-- Inverse chart comparison of a named basis is its original domain
basis under the original constant splitting. -/
theorem fixedSetChart_split_inv_basis (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) (hc : c.PreservesOperations)
    (j : L.Quantity) (x : L.Domain j) (U : T.base.Opens) :
    (freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T j)
      (hD j) (c.split j)).inv.val.app (op U)
        ((SheafOfModules.freeSection (R := T.base.ringCatSheaf)
          (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i))).val (op U)) =
    (freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T j)
      (hD j) (Iso.refl _)).inv.val.app (op U)
        ((SheafOfModules.freeSection (R := T.base.ringCatSheaf) x).val (op U)) := by
  let D := (fixedSetPrimitiveStructure L).setCarrier T j
  let i := freeFppfSetModuleSplitIso D (hD j) (Iso.refl _)
  let i' := freeFppfSetModuleSplitIso D (hD j) (c.split j)
  let a := splitFreeModuleChangeSplitting (Iso.refl D.val) (c.split j)
  have eq := congrArg Iso.hom
    (freeFppfSetModuleSplitIso_conjugation D (hD j) (Iso.refl _) (c.split j))
  change i.inv ≫ i'.hom = a.hom at eq
  have basis : SheafOfModules.sectionsMap a.hom
      (SheafOfModules.freeSection (R := T.base.ringCatSheaf) x) =
      SheafOfModules.freeSection (R := T.base.ringCatSheaf)
        (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)) := by
    change SheafOfModules.sectionsMap (splitSetFreeModuleMap T.base
      ((Iso.refl D.val).inv ≫ (c.split j).hom)) _ = _
    erw [Iso.refl_inv, Category.id_comp]
    exact fixedSetChart_freeMap_basis L T c hc j x
  apply moduleIso_inv_apply i' U
  calc
    _ = a.hom.val.app (op U)
        ((SheafOfModules.freeSection (R := T.base.ringCatSheaf) x).val (op U)) :=
      congrArg (fun m => m.val.app (op U)
        ((SheafOfModules.freeSection (R := T.base.ringCatSheaf) x).val (op U))) eq
    _ = _ := congrArg (fun s => s.val (op U)) basis

/-- The actual inverse type comparison retains the original cokernel
projection on the free generator module. -/
theorem fixedSetQuantityTypeIso_inv (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (j : L.Quantity) :
    (fixedSetQuantityTypeIso L T hD j).inv =
      (freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T j)
        (hD j) (Iso.refl _)).inv ≫
      cokernel.π ((fixedSetPrimitiveStructure L).sheafLinearExpression T hD
        ((fixedSetQuantityProblem L).quantities.type j).differential) := by
  change (cokernelZeroIsoTarget ≪≫
    freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T j)
      (hD j) (Iso.refl _)).inv = _
  rw [Iso.trans_inv, cokernelZeroIsoTarget_inv]
  rfl

/-- On every original operation-preserving affine chart, its named
coordinate is the restriction of the actual scalar coordinate section. -/
theorem fixedSetChartCoordinate_eq_section (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues (fixedSetQuantityProblem L) T hD (unitModule T.base))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) (hc : c.PreservesOperations)
    (U : T.base.affineOpens) (j : L.Quantity) (x : L.Domain j) :
    fixedSetChartCoordinate L T c U
      (originalCandidateOnChart (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) T c U q) ⟨j, x⟩ =
      (fixedSetQuantityHomEquiv L T hD j (q j) x).val (op U.1) := by
  rw [fixedSetChartCoordinate_original, fixedSetQuantityHomEquiv_section]
  apply congrArg ((q j).val.app (op U.1))
  change (cokernel.π ((fixedSetPrimitiveStructure L).sheafLinearExpression T hD
      ((fixedSetQuantityProblem L).quantities.type j).differential)).val.app (op U.1)
        ((freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T j)
          (hD j) (c.split j)).inv.val.app (op U.1)
            ((splitFreeModuleAffineSections T.base (c.Label j) U).inv
              (Finsupp.single (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)) 1))) = _
  rw [splitFreeModuleAffineSections_inv_single]
  erw [fixedSetChart_split_inv_basis L T hD c hc j x U.1]
  rw [fixedSetQuantityTypeIso_inv]
  rfl

/-- The normalized structure-sheaf pullback sends a scalar endomorphism
to its actual image under the scheme's section-ring map. -/
theorem fixedSetUnitPullback_top {X Y : Scheme.{u}} (f : Y ⟶ X)
    (m : unitModule X ⟶ unitModule X) :
    ((unitModule Y).unitHomEquiv
      ((RealizationFamilies.unitModulePullbackIso f).inv ≫
        (Scheme.Modules.pullback f).map m ≫ (RealizationFamilies.unitModulePullbackIso f).hom)).val (op ⊤) =
      f.appTop (((unitModule X).unitHomEquiv m).val (op ⊤)) := by
  let u := RealizationFamilies.unitModulePullbackIso f
  let P := Scheme.Modules.pullback f
  let Q := Scheme.Modules.pushforward f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let d := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let c := u.inv ≫ P.map m ≫ u.hom
  have hu := RealizationFamilies.unitModulePullbackIso_homEquiv f
  rw [Adjunction.homEquiv_unit] at hu
  change adj.unit.app (unitModule X) ≫ Q.map u.hom = d at hu
  have hc : u.hom ≫ c = P.map m ≫ u.hom := by
    dsimp only [c]
    rw [← Category.assoc, u.hom_inv_id, Category.id_comp]
  have hn : m ≫ adj.unit.app (unitModule X) =
      adj.unit.app (unitModule X) ≫ Q.map (P.map m) := adj.unit.naturality m
  have hm : d ≫ Q.map c = m ≫ d := by
    calc
      d ≫ Q.map c = (adj.unit.app (unitModule X) ≫ Q.map u.hom) ≫ Q.map c :=
        congrArg (fun z => z ≫ Q.map c) hu.symm
      _ = adj.unit.app (unitModule X) ≫ Q.map (P.map m ≫ u.hom) := by
        rw [Category.assoc, ← Q.map_comp, hc]
      _ = m ≫ d := by
        rw [Q.map_comp, ← Category.assoc, ← hn]
        change (m ≫ adj.unit.app (unitModule X)) ≫ Q.map u.hom = _
        rw [Category.assoc, hu]
  have value := congrArg (fun h : unitModule X ⟶ Q.obj (unitModule Y) =>
    h.val.app (op ⊤) (1 : Γ(X, ⊤))) hm
  change c.val.app (op ⊤) (f.appTop (1 : Γ(X, ⊤))) =
    f.appTop (m.val.app (op ⊤) (1 : Γ(X, ⊤))) at value
  simpa only [map_one] using value

/-- Inverse image on opens is final: the whole target scheme gives a terminal structured arrow above each source open. -/
private theorem fixedSetOpensFinal {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (TopologicalSpace.Opens.map f.base).Final :=
  ⟨fun U => by
    let A : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
      StructuredArrow.mk (homOfLE (show U ≤ f ⁻¹ᵁ (⊤ : X.Opens) from by simp))
    exact isConnected_of_isTerminal (StructuredArrow U (TopologicalSpace.Opens.map f.base))
      (x := A)
      { lift := fun B => StructuredArrow.homMk (homOfLE le_top)
        uniq := fun B m _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }⟩

/-- The original free-sheaf basis inclusion commutes with arbitrary
scheme pullback and its normalized unit comparison. -/
theorem fixedSetFreeBasis_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) (D : Type u) (x : D) :
    (Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf) x) ≫
        (splitFreeModulePullbackIso f D).hom =
      (RealizationFamilies.unitModulePullbackIso f).hom ≫
        SheafOfModules.ιFree (R := Y.ringCatSheaf) x := by
  letI := fixedSetOpensFinal f
  exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom x

/-- The actual original named quantity input, as a map from the structure sheaf. -/
def fixedSetQuantityGenerator (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (j : L.Quantity) (x : L.Domain j) :
    unitModule T.base ⟶ originalQuantityTypeSheaf (fixedSetPrimitiveStructure L)
      ((fixedSetQuantityProblem L).quantities.type j) T hD :=
  SheafOfModules.ιFree (R := T.base.ringCatSheaf) x ≫ (fixedSetQuantityTypeIso L T hD j).inv

/-- Coordinate readout is the original quantity map applied to its actual
named input, interpreted by the unit-sheaf universal property. -/
theorem fixedSetQuantityHomEquiv_unitHom (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (j : L.Quantity)
    (q : originalQuantityTypeSheaf (fixedSetPrimitiveStructure L)
      ((fixedSetQuantityProblem L).quantities.type j) T hD ⟶ unitModule T.base)
    (x : L.Domain j) :
    fixedSetQuantityHomEquiv L T hD j q x =
      (unitModule T.base).unitHomEquiv (fixedSetQuantityGenerator L T hD j x ≫ q) := by
  rfl

/-- The original constant domains give an actual common chart on every test. -/
def fixedSetCanonicalChart (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k)))) :
    CommonSplittingChart (fixedSetPrimitiveStructure L) T where
  Label := L.Domain
  split _ := Iso.refl _
  setMap o _ := o.2

/-- Its nullary operations are exactly the original domain names. -/
theorem fixedSetCanonicalChart_operations (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k)))) :
    (fixedSetCanonicalChart L T).PreservesOperations := by
  intro o
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V s
  apply LocallyConstant.ext
  intro x
  rfl

/-- The original identity test of the coefficient scheme. -/
abbrev fixedSetIdentityTest :
    CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))) :=
  ⟨Spec (CommRingCat.of k), fixedSetBasePoint⟩

/-- The entire coefficient spectrum is an actual affine open. -/
abbrev fixedSetBaseAffineTop : (Spec (CommRingCat.of k)).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

/-- The scalar algebra on the identity affine chart is the original
spectrum section comparison, in its actual inverse direction. -/
theorem fixedSetBaseAffineAlgebra_map (L : Presentation k A) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra
      (fixedSetIdentityTest (k := k)) (fixedSetBaseAffineTop (k := k))
    algebraMap k Γ(Spec (CommRingCat.of k), ⊤) = (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := by
  change ((Spec (CommRingCat.of k)).presheaf.map (𝟙 (op ⊤))).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The actual scalar readback on the identity spectrum is a coefficient algebra map. -/
def fixedSetBaseScalarBack (L : Presentation k A) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra
      (fixedSetIdentityTest (k := k)) (fixedSetBaseAffineTop (k := k))
    Γ(Spec (CommRingCat.of k), ⊤) →ₐ[k] k := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra
    (fixedSetIdentityTest (k := k)) (fixedSetBaseAffineTop (k := k))
  exact {
    toRingHom := (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
    commutes' r := by
      rw [fixedSetBaseAffineAlgebra_map]
      exact (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.apply_symm_apply r }

/-- Constant original domains have the original free-module pullback
transition, with no extra relabeling on its target. -/
theorem fixedSetFreeTypeTransition (L : Presentation k A)
    {T T' : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k)))}
    (f : T' ⟶ T)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T' j).IsLocallySplit)
    (j : L.Quantity) :
    (fixedSetPrimitiveStructure L).typeTransition (fixedSetQuantityProblem_valid L).1 f hD hD' (.freeSet j) =
      (freeFppfSetModulePullbackIso ((fixedSetPrimitiveStructure L).setCarrier T j) (hD j) f.base).hom := by
  haveI : IsIso ((fixedSetPrimitiveStructure L).setTransition f j) :=
    (fixedSetQuantityProblem_valid L).1.2 f j
  change (freeFppfSetModulePullbackIso ((fixedSetPrimitiveStructure L).setCarrier T j) (hD j) f.base).hom ≫
    (freeFppfSetModuleIso _ _ _ _ (asIso ((fixedSetPrimitiveStructure L).setTransition f j))).hom = _
  have he : asIso ((fixedSetPrimitiveStructure L).setTransition f j) =
      Iso.refl ((fixedSetPrimitiveStructure L).setCarrier T' j) := by
    apply Iso.ext
    rfl
  rw [he]
  erw [freeFppfSetModuleIso_refl]
  exact Category.comp_id _

/-- A square commuting with the forward maps of two isomorphisms also commutes along their inverse edges. -/
private theorem fixedSet_inverse_square {C : Type*} [Category C]
    {A B X Y : C} (i : A ≅ B) (j : X ≅ Y) (u : B ⟶ Y) (v : A ⟶ X)
    (h : i.hom ≫ u = v ≫ j.hom) : i.inv ≫ v = u ≫ j.inv := by
  apply (cancel_mono j.hom).1
  simp only [Category.assoc, j.inv_hom_id, Category.comp_id]
  rw [← h, i.inv_hom_id_assoc]

/-- The original scalar section, pulled to an affine test over Spec k,
is the image of its original coefficient under that test's algebra map. -/
theorem fixedSetScalar_pullback_affine (L : Presentation k A)
    (T' : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (f : T' ⟶ fixedSetIdentityTest (k := k)) (U : T'.base.affineOpens)
    (s : (unitModule (Spec (CommRingCat.of k))).sections) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T' U
    (T'.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
      (f.base.appTop (s.val (op ⊤))) =
        algebraMap k Γ(T'.base, U.1) (fixedSetScalarEquiv s) := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T' U
  have hf : f.base = (fixedSetPrimitiveStructure L).baseMap T' := by
    have hw := (fixedSetQuantityProblem_valid L).2.2.2.2.1 f
    change f.base ≫ 𝟙 (Spec (CommRingCat.of k)) = (fixedSetPrimitiveStructure L).baseMap T' at hw
    exact (Category.comp_id f.base).symm.trans hw
  rw [hf]
  change (T'.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
      (((fixedSetPrimitiveStructure L).baseMap T').appTop (s.val (op ⊤))) =
    (T'.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
      (((fixedSetPrimitiveStructure L).baseMap T').appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (s.val (op ⊤)))))
  exact congrArg (fun r => (T'.base.presheaf.map
    (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
      (((fixedSetPrimitiveStructure L).baseMap T').appTop r))
    ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm_apply_apply _).symm

/-- The actual coefficient-spectrum algebra map both preserves and
reflects the original Chapter 5 Laws. -/
theorem fixedSetHolds_base_iff (L : Presentation k A) (q : L.Candidate k) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra
      (fixedSetIdentityTest (k := k)) (fixedSetBaseAffineTop (k := k))
    L.Holds (fun j x => algebraMap k Γ(Spec (CommRingCat.of k), ⊤) (q j x)) ↔ L.Holds q := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra
    (fixedSetIdentityTest (k := k)) (fixedSetBaseAffineTop (k := k))
  constructor
  · intro h
    have back := (L.map (fixedSetBaseScalarBack L)
      ⟨fun j x => algebraMap k Γ(Spec (CommRingCat.of k), ⊤) (q j x), h⟩).property
    change L.Holds (fun j x => fixedSetBaseScalarBack L
      (algebraMap k Γ(Spec (CommRingCat.of k), ⊤) (q j x))) at back
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using back
  · intro h
    exact (L.map (Algebra.ofId k Γ(Spec (CommRingCat.of k), ⊤)) ⟨q, h⟩).property

/-- Compatibility on generators and quotient projections gives the corresponding square for the generator followed by its quotient projection. -/
private theorem fixedSet_generated_map_chase {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) {U V W : C} {U' V' W' : D}
    (a : U ⟶ V) (b : U' ⟶ V') (π : V ⟶ W) (π' : V' ⟶ W')
    (g : P.obj V ⟶ V') (u : P.obj U ⟶ U') (p : P.obj W ⟶ W')
    (ha : P.map a ≫ g = u ≫ b) (hπ : P.map π ≫ p = g ≫ π') :
    P.map (a ≫ π) ≫ p = u ≫ b ≫ π' := by
  rw [P.map_comp, Category.assoc, hπ, ← Category.assoc, ha, Category.assoc]

/-- The named input retains the original zero-differential quotient projection. -/
theorem fixedSetQuantityGenerator_factor (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (j : L.Quantity) (x : L.Domain j) :
    fixedSetQuantityGenerator L T hD j x =
      (SheafOfModules.ιFree (R := T.base.ringCatSheaf) x ≫
        (freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T j)
          (hD j) (Iso.refl _)).inv) ≫
        cokernel.π ((fixedSetPrimitiveStructure L).sheafLinearExpression T hD
          ((fixedSetQuantityProblem L).quantities.type j).differential) := by
  unfold fixedSetQuantityGenerator
  rw [fixedSetQuantityTypeIso_inv]
  exact (Category.assoc _ _ _).symm

/-- The actual named original quantity input commutes with arbitrary
structure pullback, through the original syntax-induced type comparison. -/
theorem fixedSetQuantityGenerator_pullback (L : Presentation k A)
    {T T' : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k)))}
    (f : T' ⟶ T)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T' j).IsLocallySplit)
    (j : L.Quantity) (x : L.Domain j) :
    (Scheme.Modules.pullback f.base).map (fixedSetQuantityGenerator L T hD j x) ≫
      ((fixedSetPrimitiveStructure L).quantityTypePullbackIso (fixedSetQuantityProblem_valid L).1
        (fixedSetQuantityProblem_valid L).2.1 (fixedSetQuantityProblem_valid L).2.2.2.2.1
          f hD hD' ((fixedSetQuantityProblem L).quantities.type j)).hom =
      (RealizationFamilies.unitModulePullbackIso f.base).hom ≫
        fixedSetQuantityGenerator L T' hD' j x := by
  let P := Scheme.Modules.pullback f.base
  let u := RealizationFamilies.unitModulePullbackIso f.base
  let i := freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T j) (hD j)
    (X := L.Domain j) (Iso.refl _)
  let i' := freeFppfSetModuleSplitIso ((fixedSetPrimitiveStructure L).setCarrier T' j) (hD' j)
    (X := L.Domain j) (Iso.refl _)
  let v := freeFppfSetModulePullbackIso ((fixedSetPrimitiveStructure L).setCarrier T j) (hD j) f.base
  let s := splitFreeModulePullbackIso f.base (L.Domain j)
  let p := (fixedSetPrimitiveStructure L).quantityTypePullbackIso (fixedSetQuantityProblem_valid L).1
    (fixedSetQuantityProblem_valid L).2.1 (fixedSetQuantityProblem_valid L).2.2.2.2.1
      f hD hD' ((fixedSetQuantityProblem L).quantities.type j)
  let π := cokernel.π ((fixedSetPrimitiveStructure L).sheafLinearExpression T hD
    ((fixedSetQuantityProblem L).quantities.type j).differential)
  let π' := cokernel.π ((fixedSetPrimitiveStructure L).sheafLinearExpression T' hD'
    ((fixedSetQuantityProblem L).quantities.type j).differential)
  have hs := freeFppfSetModuleSplitIso_constant_pullback f.base (L.Domain j) (hD j) (hD' j)
  change (P.mapIso i).hom ≫ s.hom = v.hom ≫ i'.hom at hs
  have hi := fixedSet_inverse_square (P.mapIso i) i' s.hom v.hom hs
  change P.map i.inv ≫ v.hom = s.hom ≫ i'.inv at hi
  have hb := fixedSetFreeBasis_pullback f.base (L.Domain j) x
  have hf := fixedSet_generated_map_chase P
    (SheafOfModules.ιFree (R := T.base.ringCatSheaf) x)
    (SheafOfModules.ιFree (R := T'.base.ringCatSheaf) x)
    i.inv i'.inv s.hom u.hom v.hom hb hi
  have hp := (fixedSetPrimitiveStructure L).quantityTypePullbackIso_π
    (fixedSetQuantityProblem_valid L).1 (fixedSetQuantityProblem_valid L).2.1
    (fixedSetQuantityProblem_valid L).2.2.2.2.1 f hD hD'
    ((fixedSetQuantityProblem L).quantities.type j)
  change P.map π ≫ p.hom =
    (fixedSetPrimitiveStructure L).typeTransition (fixedSetQuantityProblem_valid L).1
      f hD hD' (.freeSet j) ≫ π' at hp
  rw [fixedSetFreeTypeTransition] at hp
  have hz := fixedSet_generated_map_chase P
    (SheafOfModules.ιFree (R := T.base.ringCatSheaf) x ≫ i.inv)
    (SheafOfModules.ιFree (R := T'.base.ringCatSheaf) x ≫ i'.inv)
    π π' v.hom u.hom p.hom hf hp
  simpa only [fixedSetQuantityGenerator_factor, Category.assoc] using hz

/-- Restricting actual quantity maps carries their original named scalar
coordinate through the actual map of global section rings. -/
theorem fixedSetQuantityReadout_restrict_top (L : Presentation k A)
    {T T' : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k)))}
    (f : T' ⟶ T)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T' j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues (fixedSetQuantityProblem L) T hD (unitModule T.base))
    (j : L.Quantity) (x : L.Domain j) :
    (fixedSetQuantityHomEquiv L T' hD' j
      (restrictOriginalQuantities (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) f q j) x).val (op ⊤) =
    f.base.appTop ((fixedSetQuantityHomEquiv L T hD j (q j) x).val (op ⊤)) := by
  let P := Scheme.Modules.pullback f.base
  let u := RealizationFamilies.unitModulePullbackIso f.base
  let a := fixedSetQuantityGenerator L T hD j x
  let b := fixedSetQuantityGenerator L T' hD' j x
  let p := (fixedSetPrimitiveStructure L).quantityTypePullbackIso (fixedSetQuantityProblem_valid L).1
    (fixedSetQuantityProblem_valid L).2.1 (fixedSetQuantityProblem_valid L).2.2.2.2.1
      f hD hD' ((fixedSetQuantityProblem L).quantities.type j)
  have h := fixedSetQuantityGenerator_pullback L f hD hD' j x
  change P.map a ≫ p.hom = u.hom ≫ b at h
  have hi := fixedSet_inverse_square u p b (P.map a) h.symm
  have eq : b ≫ restrictOriginalQuantities (fixedSetQuantityProblem L)
      (fixedSetQuantityProblem_valid L) f q j = u.inv ≫ P.map (a ≫ q j) ≫ u.hom := by
    calc
      _ = (b ≫ p.inv) ≫ P.map (q j) ≫ u.hom := by
        change b ≫ (p.inv ≫ P.map (q j) ≫ u.hom) = _
        exact (Category.assoc _ _ _).symm
      _ = (u.inv ≫ P.map a) ≫ P.map (q j) ≫ u.hom :=
        congrArg (fun z => z ≫ P.map (q j) ≫ u.hom) hi.symm
      _ = _ := by rw [P.map_comp]; simp only [Category.assoc]
  rw [fixedSetQuantityHomEquiv_unitHom, fixedSetQuantityHomEquiv_unitHom]
  change ((unitModule T'.base).unitHomEquiv (b ≫
    restrictOriginalQuantities (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) f q j)).val (op ⊤) = _
  rw [eq]
  exact fixedSetUnitPullback_top f.base (a ≫ q j)

/-- Every actual restricted affine chart reads the image of the original
Chapter 5 candidate coordinate under its coefficient algebra map. -/
theorem fixedSetRestrictedCoordinate_eq_scalar (L : Presentation k A)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier
      (fixedSetIdentityTest (k := k)) j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues (fixedSetQuantityProblem L)
      (fixedSetIdentityTest (k := k)) hD (unitModule (Spec (CommRingCat.of k))))
    (T' : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (f : T' ⟶ fixedSetIdentityTest (k := k))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T') (hc : c.PreservesOperations)
    (U : T'.base.affineOpens) (j : L.Quantity) (x : L.Domain j) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T' U
    fixedSetChartCoordinate L T' c U
      (originalCandidateOnChart (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) T' c U
        (restrictOriginalQuantities (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) f q)) ⟨j, x⟩ =
      algebraMap k Γ(T'.base, U.1) (fixedSetOriginalCandidateEquiv L hD q j x) := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T' U
  let hD' := fun j => carrier_locallySplit_along (fixedSetQuantityProblem_valid L).1 f j (hD j)
  let qr := restrictOriginalQuantities (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) f q
  let s := fixedSetQuantityHomEquiv L (fixedSetIdentityTest (k := k)) hD j (q j) x
  let s' := fixedSetQuantityHomEquiv L T' hD' j (qr j) x
  rw [fixedSetChartCoordinate_eq_section L T' hD' qr c hc U j x]
  have ht := fixedSetQuantityReadout_restrict_top L f hD hD' q j x
  change s'.val (op ⊤) = f.base.appTop (s.val (op ⊤)) at ht
  have hs := s'.property (homOfLE (show U.1 ≤ ⊤ from le_top)).op
  change (T'.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
      (s'.val (op ⊤)) = s'.val (op U.1) at hs
  calc
    _ = (T'.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
        (s'.val (op ⊤)) := hs.symm
    _ = (T'.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
        (f.base.appTop (s.val (op ⊤))) :=
      congrArg (T'.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom ht
    _ = _ := fixedSetScalar_pullback_affine L T' f U s

/-- The original all-test primitive Laws are exactly the Chapter 5 Laws
on the actual scalar coordinate readout at the coefficient spectrum. -/
theorem fixedSetOriginalLawsHold_iff_holds (L : Presentation k A)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier
      (fixedSetIdentityTest (k := k)) j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues (fixedSetQuantityProblem L)
      (fixedSetIdentityTest (k := k)) hD (unitModule (Spec (CommRingCat.of k)))) :
    OriginalLawsHold (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L)
      (fixedSetIdentityTest (k := k)) q ↔ L.Holds (fixedSetOriginalCandidateEquiv L hD q) := by
  constructor
  · intro h
    let T := fixedSetIdentityTest (k := k)
    let c := fixedSetCanonicalChart L T
    let U := fixedSetBaseAffineTop (k := k)
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    have hc := fixedSetCanonicalChart_operations L T
    have hU := (fixedSetOriginalLawsHold_iff_charts L T hD q).mp h T (𝟙 T) c U hc
    have hm : L.Holds (fun j x => algebraMap k Γ(T.base, U.1)
        (fixedSetOriginalCandidateEquiv L hD q j x)) := by
      simpa only [Presentation.Holds,
        fixedSetRestrictedCoordinate_eq_scalar L hD q T (𝟙 T) c hc U] using hU
    exact (fixedSetHolds_base_iff L (fixedSetOriginalCandidateEquiv L hD q)).mp hm
  · intro h
    apply (fixedSetOriginalLawsHold_iff_charts L (fixedSetIdentityTest (k := k)) hD q).mpr
    intro T' f c U hc
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T' U
    have hm := (L.map (Algebra.ofId k Γ(T'.base, U.1))
      ⟨fixedSetOriginalCandidateEquiv L hD q, h⟩).property
    change L.Holds (fun j x => algebraMap k Γ(T'.base, U.1)
      (fixedSetOriginalCandidateEquiv L hD q j x)) at hm
    simpa only [Presentation.Holds,
      fixedSetRestrictedCoordinate_eq_scalar L hD q T' f c hc U] using hm

/-- The actual original fixed-set quantity/Law models recover precisely
the original Chapter 5 model set, with the actual quantity coordinate maps. -/
def fixedSetOriginalModelsEquivalence (L : Presentation k A)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier
      (fixedSetIdentityTest (k := k)) j).IsLocallySplit) :
    OriginalModel (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L)
      (fixedSetIdentityTest (k := k)) hD ≃ L.Model k :=
  Equiv.subtypeEquiv (fixedSetOriginalCandidateEquiv L hD)
    (fixedSetOriginalLawsHold_iff_holds L hD)

end SHIGURE.StackQuantities
