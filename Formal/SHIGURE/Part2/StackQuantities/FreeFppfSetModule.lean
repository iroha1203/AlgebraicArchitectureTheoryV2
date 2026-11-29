import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections
import Formal.SHIGURE.Part2.Schemes.FppfSubcanonical
import Formal.SHIGURE.Part2.Schemes.Effective.FppfStack
import Formal.SHIGURE.Part2.Schemes.TensorPullback
import Formal.SHIGURE.Part2.Schemes.CoreDescent
import Formal.SHIGURE.Part2.StackQuantities.PrimitiveTypes
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Free module sheaves on a splitting chart

The constructions in this file use the labels of an actual constant-sheaf
splitting. The index type is arbitrary: affine sections are finitely
supported functions, and quasi-coherence uses `tildeFinsupp`.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- Identify regular functions with maps to the affine line over the integers,
naturally in the test scheme. -/
private def globalSectionsRepresentable :
    yoneda.obj (Spec (CommRingCat.of (MvPolynomial PUnit (ULift.{u} ℤ)))) ≅
      Scheme.Γ.{u} ⋙ forget CommRingCat.{u} :=
  NatIso.ofComponents (fun Y =>
    ((AffineSpace.toSpecMvPolyIntEquiv PUnit).trans
      (Equiv.funUnique PUnit Γ(Y.unop, ⊤))).toIso)
    (by intro X Y f; ext g; rfl)

/-- Recover ring-valued sheaf descent from descent of the underlying sets.
The pointwise amalgamation preserves ring operations by local uniqueness. -/
private theorem ringPresheaf_isSheaf_of_types {C : Type*} [Category C]
    {J : GrothendieckTopology C} (R : Cᵒᵖ ⥤ RingCat.{u})
    (hR : Presheaf.IsSheaf J (R ⋙ forget RingCat.{u})) : Presheaf.IsSheaf J R := by
  rw [isSheaf_iff_isSheaf_of_type] at hR
  intro E X S hS s hs
  let H := hR S hS
  let v (a : E) : Presieve.FamilyOfElements (R ⋙ forget RingCat) S.arrows :=
    fun Y f hf => (s f hf : E ⟶ R.obj (op Y)).hom a
  have hv (a : E) : (v a).Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ w
    have e := hs g₁ g₂ hf₁ hf₂ w
    change (s f₁ hf₁ : E ⟶ R.obj (op Y₁)) ≫ R.map g₁.op =
      (s f₂ hf₂ : E ⟶ R.obj (op Y₂)) ≫ R.map g₂.op at e
    exact ConcreteCategory.congr_hom e a
  let g (a : E) : R.obj (op X) := H.amalgamate (v a) (hv a)
  have hg (a : E) {Y : C} (f : Y ⟶ X) (hf : S f) :
      R.map f.op (g a) = (s f hf : E ⟶ R.obj (op Y)).hom a := H.valid_glue (hv a) f hf
  have ext (a b : R.obj (op X))
      (h : ∀ {Y : C} (f : Y ⟶ X) (hf : S f), R.map f.op a = R.map f.op b) : a = b :=
    H.isSeparatedFor.ext (fun {Y} {f} hf => h f hf)
  let φ : E ⟶ R.obj (op X) := RingCat.ofHom
    { toFun := g
      map_one' := by
        apply ext
        intro Y f hf
        rw [hg 1 f hf, (R.map f.op).hom.map_one, (s f hf : E ⟶ _).hom.map_one]
      map_mul' := by
        intro a b
        apply ext
        intro Y f hf
        rw [hg (a * b) f hf, (R.map f.op).hom.map_mul, hg a f hf, hg b f hf,
          (s f hf : E ⟶ _).hom.map_mul]
      map_zero' := by
        apply ext
        intro Y f hf
        rw [hg 0 f hf, (R.map f.op).hom.map_zero, (s f hf : E ⟶ _).hom.map_zero]
      map_add' := by
        intro a b
        apply ext
        intro Y f hf
        rw [hg (a + b) f hf, (R.map f.op).hom.map_add, hg a f hf, hg b f hf,
          (s f hf : E ⟶ _).hom.map_add] }
  refine ⟨φ, ?_, ?_⟩
  · intro Y f hf
    change φ ≫ R.map f.op = (s f hf : E ⟶ R.obj (op Y))
    ext a
    exact hg a f hf
  · intro ψ hψ
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    apply ext
    intro Y f hf
    have e := hψ f hf
    change (ψ : E ⟶ R.obj (op X)) ≫ R.map f.op = (s f hf : E ⟶ R.obj (op Y)) at e
    exact (ConcreteCategory.congr_hom e a).trans (hg a f hf).symm

/-- Regular functions form an fppf sheaf of rings: the underlying set presheaf
is represented by the affine line, and its ring operations descend uniquely. -/
private theorem structureRingPresheaf_isSheaf :
    Presheaf.IsSheaf fppfTopology.{u}
      (Scheme.Γ.{u} ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := by
  apply ringPresheaf_isSheaf_of_types
  exact (Presheaf.isSheaf_of_iso_iff globalSectionsRepresentable).mp
    (fppfTopology.yoneda.obj _).cond

/-- The structure-ring presheaf on the actual slice site. -/
def fppfStructureRingPresheaf (T : Scheme.{u}) : (Over T)ᵒᵖ ⥤ RingCat.{u} :=
  (Over.forget T).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

/-- The fppf structure sheaf of rings, constructed by descent of regular functions. -/
def fppfStructureRingSheaf (T : Scheme.{u}) : Sheaf (fppfTopology.over T) RingCat.{u} :=
  (fppfTopology.overPullback RingCat T).obj
    ⟨Scheme.Γ ⋙ forget₂ CommRingCat RingCat, structureRingPresheaf_isSheaf⟩

/-- The sectionwise free module presheaf on the original fppf set sheaf.
This is the input to module sheafification, before taking Zariski sections. -/
def fppfFreePresheaf {T : Scheme.{u}} (D : FppfSetCarrier T) :
    PresheafOfModules.{u} (fppfStructureRingPresheaf T) :=
  PresheafOfModules.freeObj D.val

/-- Each actual local set section gives a basis vector in the free presheaf. -/
def fppfFreePresheafGenerator {T : Scheme.{u}} (D : FppfSetCarrier T) :
    D.val ⟶ (fppfFreePresheaf D).presheaf ⋙ forget AddCommGrpCat :=
  PresheafOfModules.freeAdjunctionUnit _ D.val

/-- The universal property before sheafification retains every local section
and its restriction map on the fppf slice. -/
def fppfFreePresheafHomEquiv {T : Scheme.{u}} (D : FppfSetCarrier T)
    (M : PresheafOfModules.{u} (fppfStructureRingPresheaf T)) :
    (fppfFreePresheaf D ⟶ M) ≃ (D.val ⟶ M.presheaf ⋙ forget AddCommGrpCat) :=
  PresheafOfModules.freeHomEquiv

/-- Local sections, rather than the global-section set, index the objectwise
free presheaf modules. -/
def fppfFreePresheafSections {T : Scheme.{u}} (D : FppfSetCarrier T)
    (Y : Over T) :
    (fppfFreePresheaf D).obj (op Y) ≅
      ModuleCat.of Γ(Y.left, ⊤) (D.val.obj (op Y) →₀ Γ(Y.left, ⊤)) :=
  Iso.refl _

/-- The free module sheaf on the label set of a splitting chart. -/
def splitFreeModule (T : Scheme.{u}) (X : Type u) : T.Modules :=
  SheafOfModules.free (R := T.ringCatSheaf) X

/-- The actual free-module map induced by a map of splitting labels. -/
def splitFreeModuleMap (T : Scheme.{u}) {X Y : Type u} (f : X → Y) :
    splitFreeModule T X ⟶ splitFreeModule T Y :=
  SheafOfModules.freeMap (R := T.ringCatSheaf) f

/-- A label map sends each basis inclusion to its image-label inclusion. -/
@[reassoc]
theorem splitFreeModuleMap_generator (T : Scheme.{u}) {X Y : Type u}
    (f : X → Y) (x : X) :
    SheafOfModules.ιFree (R := T.ringCatSheaf) x ≫ splitFreeModuleMap T f =
      SheafOfModules.ιFree (f x) :=
  SheafOfModules.ιFree_freeMap (R := T.ringCatSheaf) f x

/-- Inverse image of opens is final because each structured-arrow category
has the terminal object given by the whole target scheme. -/
private theorem opensMapFinal {T T' : Scheme.{u}} (f : T' ⟶ T) :
    (TopologicalSpace.Opens.map f.base).Final :=
  ⟨fun U => by
    let A : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
      StructuredArrow.mk (homOfLE (show U ≤ f ⁻¹ᵁ (⊤ : T.Opens) from by simp))
    exact isConnected_of_isTerminal (StructuredArrow U (TopologicalSpace.Opens.map f.base))
      (x := A)
      { lift := fun B => StructuredArrow.homMk (homOfLE le_top)
        uniq := fun B m _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }⟩

/-- Arbitrary scheme pullback preserves the free module on the same labels. -/
def splitFreeModulePullbackIso {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (Scheme.Modules.pullback f).obj (splitFreeModule T X) ≅ splitFreeModule T' X := by
  letI := opensMapFinal f
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom X

/-- Pullback of a label map is the same label map after coefficient change. -/
@[reassoc]
theorem splitFreeModulePullbackIso_naturality {T T' : Scheme.{u}} (f : T' ⟶ T)
    {X Y : Type u} (g : X → Y) :
    (Scheme.Modules.pullback f).map (splitFreeModuleMap T g) ≫
        (splitFreeModulePullbackIso f Y).hom =
      (splitFreeModulePullbackIso f X).hom ≫ splitFreeModuleMap T' g := by
  letI := opensMapFinal f
  exact SheafOfModules.pullbackObjFreeIso_hom_naturality f.toRingCatSheafHom g

/-- The affine presentation of a free module uses all labels and finite support. -/
def splitFreeModuleAffinePresentation (T : Scheme.{u}) (X : Type u) (U : T.affineOpens) :
    tilde (ModuleCat.of Γ(T, U.1) (X →₀ Γ(T, U.1))) ≅
      (splitFreeModule T X).restrict U.property.fromSpec :=
  tildeFinsupp X ≪≫ (splitFreeModulePullbackIso U.property.fromSpec X).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app _).symm

/-- The free module on an arbitrary label set is quasi-coherent. -/
theorem splitFreeModule_quasiCoherent (T : Scheme.{u}) (X : Type u) :
    IsQuasiCoherentModule (splitFreeModule T X) := by
  intro U
  exact ⟨ModuleCat.of Γ(T, U.1) (X →₀ Γ(T, U.1)),
    ⟨splitFreeModuleAffinePresentation T X U⟩⟩

/-- Actual sections on an affine splitting chart are finitely supported
coefficients on the labels, including for infinite label sets. -/
def splitFreeModuleAffineSections (T : Scheme.{u}) (X : Type u) (U : T.affineOpens) :
    (splitFreeModule T X).val.obj (op U.1) ≅
      ModuleCat.of Γ(T, U.1) (X →₀ Γ(T, U.1)) :=
  (affineModuleSectionsIso U.property (splitFreeModule T X)).symm ≪≫
    moduleSpecΓFunctor.mapIso (splitFreeModuleAffinePresentation T X U).symm ≪≫
      (tilde.isoTop (ModuleCat.of Γ(T, U.1) (X →₀ Γ(T, U.1)))).symm

/-- The open subset on which a locally constant label takes the chosen value. -/
private def labelFiber {T : Scheme.{u}} {X : Type u} (l : LocallyConstant T X)
    (x : X) : T.Opens :=
  ⟨{t | l t = x}, l.isLocallyConstant.isOpen_fiber x⟩

/-- The open fibres of a locally constant label cover the whole scheme,
with the fibre at each point witnessed by its own label. -/
private theorem labelFiber_cover {T : Scheme.{u}} {X : Type u} (l : LocallyConstant T X) :
    (⨆ x, labelFiber l x) = ⊤ := by
  apply top_le_iff.mp
  intro t ht
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨l t, rfl⟩

/-- Extend a section over the whole scheme to a compatible section family
by restricting it to every open subset. -/
private def moduleSectionsOfTop {T : Scheme.{u}} (M : T.Modules)
    (s : M.val.obj (op ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s)
    (by
      intro U V f
      dsimp
      exact (M.val.map_comp_apply
        (homOfLE (show U.unop ≤ ⊤ from le_top)).op f s).symm.trans
          (M.val.congr_map_apply (Subsingleton.elim _ _) s))

/-- Glue the prescribed section on each open label fibre to a section over
the whole scheme. Distinct fibres have empty overlap, so compatibility follows
from equality of labels at any point of an intersection. -/
private theorem locallyConstantSection_exists {T : Scheme.{u}} {X : Type u}
    (M : T.Modules) (l : LocallyConstant T X) (s : X → M.sections) :
    ∃ t : M.val.obj (op ⊤), ∀ x,
      M.val.map (homOfLE (show labelFiber l x ≤ ⊤ from le_top)).op t =
        (s x).val (op (labelFiber l x)) := by
  let S : TopCat.Sheaf AddCommGrpCat T := ⟨M.presheaf, M.isSheaf⟩
  have hcomp : TopCat.Presheaf.IsCompatible M.presheaf (labelFiber l)
      (fun x => (s x).val (op (labelFiber l x))) := by
    intro x y
    apply M.isSheaf.section_ext
    intro t ht
    have xy : x = y := ht.1.symm.trans ht.2
    subst y
    refine ⟨_, le_rfl, ht, ?_⟩
    rfl
  obtain ⟨t, ht, _⟩ := S.existsUnique_gluing' (labelFiber l) ⊤
    (fun _ => homOfLE le_top) (labelFiber_cover l).ge
    (fun x => (s x).val (op (labelFiber l x))) hcomp
  exact ⟨t, ht⟩

/-- Glue a family of module sections along the open fibres of a locally
constant label. This construction accepts infinitely many labels. -/
def locallyConstantModuleSection {T : Scheme.{u}} {X : Type u}
    (M : T.Modules) (l : LocallyConstant T X) (s : X → M.sections) : M.sections :=
  moduleSectionsOfTop M (locallyConstantSection_exists M l s).choose

/-- Restricting the glued section to a label fibre recovers the section
prescribed for that label, by the defining gluing property. -/
private theorem locallyConstantModuleSection_fiber {T : Scheme.{u}} {X : Type u}
    (M : T.Modules) (l : LocallyConstant T X) (s : X → M.sections) (x : X) :
    (locallyConstantModuleSection M l s).val (op (labelFiber l x)) =
      (s x).val (op (labelFiber l x)) :=
  (locallyConstantSection_exists M l s).choose_spec x

/-- On any open with constant label, the glued section is the original
section with that label. -/
theorem locallyConstantModuleSection_on {T : Scheme.{u}} {X : Type u}
    (M : T.Modules) (l : LocallyConstant T X) (s : X → M.sections)
    (U : T.Opens) (x : X) (hU : ∀ t ∈ U, l t = x) :
    (locallyConstantModuleSection M l s).val (op U) = (s x).val (op U) := by
  let i : U ⟶ labelFiber l x := homOfLE hU
  calc
    _ = M.val.map i.op
        ((locallyConstantModuleSection M l s).val (op (labelFiber l x))) :=
      (PresheafOfModules.sections_property _ i.op).symm
    _ = M.val.map i.op ((s x).val (op (labelFiber l x))) :=
      congrArg (M.val.map i.op) (locallyConstantModuleSection_fiber M l s x)
    _ = _ := PresheafOfModules.sections_property _ i.op

/-- Compatible section families are determined by their value on the whole
scheme, since every other component is its restriction. -/
private theorem moduleSections_eq_of_top {T : Scheme.{u}} {M : T.Modules}
    (s t : M.sections) (h : s.val (op ⊤) = t.val (op ⊤)) : s = t := by
  apply PresheafOfModules.sections_ext
  intro U
  let i : U.unop ⟶ (⊤ : T.Opens) := homOfLE le_top
  exact (PresheafOfModules.sections_property s i.op).symm.trans
    ((congrArg (M.val.map i.op) h).trans (PresheafOfModules.sections_property t i.op))

/-- A module-sheaf morphism commutes with gluing along a locally constant label. -/
theorem locallyConstantModuleSection_map {T : Scheme.{u}} {X : Type u}
    {M N : T.Modules} (f : M ⟶ N) (l : LocallyConstant T X) (s : X → M.sections) :
    SheafOfModules.sectionsMap f (locallyConstantModuleSection M l s) =
      locallyConstantModuleSection N l (fun x => SheafOfModules.sectionsMap f (s x)) := by
  apply moduleSections_eq_of_top
  apply N.isSheaf.section_ext
  intro t ht
  let U := labelFiber l (l t)
  refine ⟨U, le_top, rfl, ?_⟩
  change N.val.map _ ((f.val.app (op ⊤))
    ((locallyConstantModuleSection M l s).val (op ⊤))) = _
  rw [← PresheafOfModules.naturality_apply]
  rw [PresheafOfModules.sections_property]
  rw [locallyConstantModuleSection_fiber]
  exact (locallyConstantModuleSection_fiber N l
    (fun x => SheafOfModules.sectionsMap f (s x)) (l t)).symm.trans
      (PresheafOfModules.sections_property _ (homOfLE (show U ≤ ⊤ from le_top)).op).symm

/-- A constant label selects the original member of the section family. -/
theorem locallyConstantModuleSection_const {T : Scheme.{u}} {X : Type u}
    (M : T.Modules) (x : X) (s : X → M.sections) :
    locallyConstantModuleSection M (LocallyConstant.const T x) s = s x := by
  apply moduleSections_eq_of_top
  exact locallyConstantModuleSection_on M (LocallyConstant.const T x) s ⊤ x
    (fun _ _ => rfl)

/-- Linearize an actual morphism between the constant fppf set sheaves.
Each constant input label has a locally constant output label, so the map
is glued on its open fibres rather than read as one global label map. -/
def splitSetFreeModuleMap (T : Scheme.{u}) {X Y : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y) :
    splitFreeModule T X ⟶ splitFreeModule T Y :=
  (SheafOfModules.freeHomEquiv (splitFreeModule T Y)).symm (fun x =>
    locallyConstantModuleSection (splitFreeModule T Y)
      (α.app (op (Over.mk (𝟙 T))) (LocallyConstant.const T x))
      (fun y => SheafOfModules.freeSection (R := T.ringCatSheaf) y))

/-- The generator image of a split-set map is the section determined by
its actual locally constant output. -/
theorem splitSetFreeModuleMap_generator (T : Scheme.{u}) {X Y : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y) (x : X) :
    SheafOfModules.sectionsMap (splitSetFreeModuleMap T α)
        (SheafOfModules.freeSection (R := T.ringCatSheaf) x) =
      locallyConstantModuleSection (splitFreeModule T Y)
        (α.app (op (Over.mk (𝟙 T))) (LocallyConstant.const T x))
        (fun y => SheafOfModules.freeSection (R := T.ringCatSheaf) y) := by
  have e := SheafOfModules.freeHomEquiv_comp_apply
    (𝟙 (splitFreeModule T X)) (splitSetFreeModuleMap T α) x
  rw [Category.id_comp (splitSetFreeModuleMap T α)] at e
  exact e.symm.trans (congrFun (Equiv.apply_symm_apply
    (SheafOfModules.freeHomEquiv (splitFreeModule T Y)) _) x)

/-- Identity of constant fppf set sheaves linearizes to the module identity. -/
theorem splitSetFreeModuleMap_id (T : Scheme.{u}) (X : Type u) :
    splitSetFreeModuleMap T (𝟙 (splitSetPresheaf T X)) = 𝟙 (splitFreeModule T X) := by
  apply (SheafOfModules.freeHomEquiv (splitFreeModule T X)).injective
  rw [splitSetFreeModuleMap, Equiv.apply_symm_apply]
  funext x
  change locallyConstantModuleSection (splitFreeModule T X) (LocallyConstant.const T x)
      (fun y => SheafOfModules.freeSection (R := T.ringCatSheaf) y) =
        SheafOfModules.freeSection (R := T.ringCatSheaf) x
  exact locallyConstantModuleSection_const _ _ _

/-- Where an input label is constant, a morphism of split set presheaves
has the same pointwise output as on that constant label, by restriction naturality. -/
private theorem splitSetMap_on {T : Scheme.{u}} {X Y : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y)
    (l : LocallyConstant T X) (U : T.Opens) (x : X)
    (hU : ∀ t ∈ U, l t = x) (t : T) (ht : t ∈ U) :
    LocallyConstant.toFun (α.app (op (Over.mk (𝟙 T))) l) t =
      LocallyConstant.toFun (α.app (op (Over.mk (𝟙 T))) (LocallyConstant.const T x)) t := by
  let i : Over.mk U.ι ⟶ Over.mk (𝟙 T) := Over.homMk U.ι (by simp)
  have e : (splitSetPresheaf T X).map i.op l =
      (splitSetPresheaf T X).map i.op (LocallyConstant.const T x) := by
    apply LocallyConstant.ext
    intro z
    exact hU z.val z.property
  have e' := congrArg (α.app (op (Over.mk U.ι))) e
  rw [FunctorToTypes.naturality, FunctorToTypes.naturality] at e'
  exact congrArg (fun z : LocallyConstant U Y => z ⟨t, ht⟩) e'

/-- Two compatible module section families agree if they agree on some open
neighbourhood of each point; sheaf separatedness gives equality at the top open. -/
private theorem moduleSections_ext_local {T : Scheme.{u}} {M : T.Modules}
    (s t : M.sections)
    (h : ∀ p : T, ∃ U : T.Opens, p ∈ U ∧ s.val (op U) = t.val (op U)) : s = t := by
  apply moduleSections_eq_of_top
  apply M.isSheaf.section_ext
  intro p hp
  obtain ⟨U, hpU, e⟩ := h p
  refine ⟨U, le_top, hpU, ?_⟩
  exact (PresheafOfModules.sections_property s (homOfLE (show U ≤ ⊤ from le_top)).op).trans
    (e.trans (PresheafOfModules.sections_property t
      (homOfLE (show U ≤ ⊤ from le_top)).op).symm)

/-- Linearization acts on every locally constant input label by its actual
image under the split fppf sheaf map. -/
theorem splitSetFreeModuleMap_locallyConstant (T : Scheme.{u}) {X Y : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y) (l : LocallyConstant T X) :
    SheafOfModules.sectionsMap (splitSetFreeModuleMap T α)
        (locallyConstantModuleSection (splitFreeModule T X) l
          (fun x => SheafOfModules.freeSection (R := T.ringCatSheaf) x)) =
      locallyConstantModuleSection (splitFreeModule T Y)
        (α.app (op (Over.mk (𝟙 T))) l)
        (fun y => SheafOfModules.freeSection (R := T.ringCatSheaf) y) := by
  apply moduleSections_ext_local
  intro p
  let a : X := l p
  let out : LocallyConstant T Y := α.app (op (Over.mk (𝟙 T))) l
  let c : LocallyConstant T Y := α.app (op (Over.mk (𝟙 T))) (LocallyConstant.const T a)
  let b : Y := c p
  let U : T.Opens := labelFiber l a ⊓ labelFiber c b
  have hl : ∀ z ∈ U, l z = a := fun z hz => hz.1
  have hc : ∀ z ∈ U, c z = b := fun z hz => hz.2
  have ho : ∀ z ∈ U, out z = b := fun z hz =>
    (splitSetMap_on α l U a hl z hz).trans (hc z hz)
  refine ⟨U, ⟨rfl, rfl⟩, ?_⟩
  let bx (x : X) := SheafOfModules.freeSection (R := T.ringCatSheaf) x
  let by' (y : Y) := SheafOfModules.freeSection (R := T.ringCatSheaf) y
  change (splitSetFreeModuleMap T α).val.app (op U)
      ((locallyConstantModuleSection (splitFreeModule T X) l bx).val (op U)) =
    (locallyConstantModuleSection (splitFreeModule T Y) out by').val (op U)
  calc
    _ = (splitSetFreeModuleMap T α).val.app (op U) ((bx a).val (op U)) :=
      congrArg ((splitSetFreeModuleMap T α).val.app (op U))
        (locallyConstantModuleSection_on _ l bx U a hl)
    _ = (locallyConstantModuleSection (splitFreeModule T Y) c by').val (op U) :=
      congrArg (fun q : (splitFreeModule T Y).sections => q.val (op U))
        (splitSetFreeModuleMap_generator T α a)
    _ = (by' b).val (op U) := locallyConstantModuleSection_on _ c by' U b hc
    _ = _ := (locallyConstantModuleSection_on _ out by' U b ho).symm

/-- Composition of actual split-set maps is preserved by their module
linearizations, including maps whose labels vary between open pieces. -/
theorem splitSetFreeModuleMap_comp (T : Scheme.{u}) {X Y Z : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y)
    (β : splitSetPresheaf T Y ⟶ splitSetPresheaf T Z) :
    splitSetFreeModuleMap T (α ≫ β) = splitSetFreeModuleMap T α ≫ splitSetFreeModuleMap T β := by
  apply (SheafOfModules.freeHomEquiv (splitFreeModule T Z)).injective
  funext x
  rw [SheafOfModules.freeHomEquiv_comp_apply
    (splitSetFreeModuleMap T α) (splitSetFreeModuleMap T β) x]
  have eα := splitSetFreeModuleMap_generator T α x
  have eβ := splitSetFreeModuleMap_locallyConstant T β
    (α.app (op (Over.mk (𝟙 T))) (LocallyConstant.const T x))
  have e := splitSetFreeModuleMap_generator T (α ≫ β) x
  have ea := SheafOfModules.freeHomEquiv_comp_apply
    (𝟙 (splitFreeModule T X)) (splitSetFreeModuleMap T α) x
  rw [Category.id_comp (splitSetFreeModuleMap T α)] at ea
  have ec := SheafOfModules.freeHomEquiv_comp_apply
    (𝟙 (splitFreeModule T X)) (splitSetFreeModuleMap T (α ≫ β)) x
  rw [Category.id_comp (splitSetFreeModuleMap T (α ≫ β))] at ec
  exact (ec.trans e).trans ((congrArg (SheafOfModules.sectionsMap
    (splitSetFreeModuleMap T β)) (ea.trans eα)).trans eβ).symm

/-- An actual isomorphism of split fppf set sheaves gives an isomorphism
of free module sheaves; the inverse laws follow from composition. -/
def splitSetFreeModuleIso (T : Scheme.{u}) {X Y : Type u}
    (e : splitSetPresheaf T X ≅ splitSetPresheaf T Y) :
    splitFreeModule T X ≅ splitFreeModule T Y where
  hom := splitSetFreeModuleMap T e.hom
  inv := splitSetFreeModuleMap T e.inv
  hom_inv_id := by
    rw [← splitSetFreeModuleMap_comp, e.hom_inv_id, splitSetFreeModuleMap_id]
  inv_hom_id := by
    rw [← splitSetFreeModuleMap_comp, e.inv_hom_id, splitSetFreeModuleMap_id]

/-- Changing a chosen splitting uses the original sheaf isomorphisms,
including their possibly locally varying label permutations. -/
def splitFreeModuleChangeSplitting {T : Scheme.{u}} {D : FppfSetCarrier T}
    {X Y : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (e' : D.val ≅ splitSetPresheaf T Y) : splitFreeModule T X ≅ splitFreeModule T Y :=
  splitSetFreeModuleIso T (e.symm ≪≫ e')

/-- Global sections of a module and its scheme pushforward coincide.
Finality of inverse image on open sets supplies the inverse. -/
def modulePushforwardSectionsEquiv {T T' : Scheme.{u}} (f : T' ⟶ T)
    (M : T'.Modules) : M.sections ≃ ((Scheme.Modules.pushforward f).obj M).sections := by
  letI := opensMapFinal f
  exact Equiv.ofBijective (SheafOfModules.pushforwardSections f.toRingCatSheafHom)
    (SheafOfModules.bijective_pushforwardSections f.toRingCatSheafHom M)

/-- Pushforward of sections respects gluing along an inverse-image locally
constant label. -/
theorem modulePushforwardSections_locallyConstant {T T' : Scheme.{u}} (f : T' ⟶ T)
    {X : Type u} (M : T'.Modules) (l : LocallyConstant T X) (s : X → M.sections) :
    modulePushforwardSectionsEquiv f M
        (locallyConstantModuleSection M (l.comap ⟨f, f.continuous⟩) s) =
      locallyConstantModuleSection ((Scheme.Modules.pushforward f).obj M) l
        (fun x => modulePushforwardSectionsEquiv f M (s x)) := by
  apply moduleSections_ext_local
  intro p
  let U := labelFiber l (l p)
  refine ⟨U, rfl, ?_⟩
  change (locallyConstantModuleSection M (l.comap ⟨f, f.continuous⟩) s).val (op (f ⁻¹ᵁ U)) = _
  exact (locallyConstantModuleSection_on M (l.comap ⟨f, f.continuous⟩) s
    (f ⁻¹ᵁ U) (l p) (fun z hz => hz)).trans
      (locallyConstantModuleSection_on ((Scheme.Modules.pushforward f).obj M) l
        (fun x => modulePushforwardSectionsEquiv f M (s x)) U (l p)
        (fun z hz => hz)).symm

/-- Pull back an actual module section by the module adjunction unit. -/
def modulePullbackSection {T T' : Scheme.{u}} (f : T' ⟶ T) (M : T.Modules)
    (s : M.sections) : ((Scheme.Modules.pullback f).obj M).sections :=
  (modulePushforwardSectionsEquiv f _).symm
    (SheafOfModules.sectionsMap ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) s)

/-- Arbitrary scheme pullback commutes with gluing on locally constant labels. -/
theorem modulePullbackSection_locallyConstant {T T' : Scheme.{u}} (f : T' ⟶ T)
    {X : Type u} (M : T.Modules) (l : LocallyConstant T X) (s : X → M.sections) :
    modulePullbackSection f M (locallyConstantModuleSection M l s) =
      locallyConstantModuleSection ((Scheme.Modules.pullback f).obj M)
        (l.comap ⟨f, f.continuous⟩) (fun x => modulePullbackSection f M (s x)) := by
  apply (modulePushforwardSectionsEquiv f ((Scheme.Modules.pullback f).obj M)).injective
  rw [modulePushforwardSections_locallyConstant]
  change (modulePushforwardSectionsEquiv f _)
    ((modulePushforwardSectionsEquiv f _).symm _) = _
  rw [Equiv.apply_symm_apply]
  refine (locallyConstantModuleSection_map
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) l s).trans ?_
  congr 1
  funext x
  exact ((modulePushforwardSectionsEquiv f _).apply_symm_apply _).symm

/-- Canonical pullback comparison for the structure sheaf as a module. -/
def modulePullbackUnitIso {T T' : Scheme.{u}} (f : T' ⟶ T) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit T.ringCatSheaf) ≅
      SheafOfModules.unit T'.ringCatSheaf := by
  letI := opensMapFinal f
  letI := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal f.toRingCatSheafHom
  exact asIso (SheafOfModules.pullbackObjUnitToUnit.{u} f.toRingCatSheafHom)

/-- The structure-sheaf map to its pushforward, followed by the pushforward
of the inverse pullback comparison, is the pullback-pushforward adjunction unit. -/
private theorem unitToPushforward_inv_pullbackUnit {T T' : Scheme.{u}} (f : T' ⟶ T) :
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map
        (modulePullbackUnitIso f).inv =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit T.ringCatSheaf) := by
  letI := opensMapFinal f
  letI := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal f.toRingCatSheafHom
  change SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
    (Scheme.Modules.pushforward f).map
      (inv (SheafOfModules.pullbackObjUnitToUnit.{u} f.toRingCatSheafHom)) = _
  rw [← SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom, Adjunction.homEquiv_unit]
  rw [Category.assoc]
  change (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit T.ringCatSheaf) ≫
    ((Scheme.Modules.pushforward f).map
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforward f).map
        (inv (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom))) = _
  rw [← (Scheme.Modules.pushforward f).map_comp, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The section pullback agrees with pulling back its map from the
structure sheaf and the canonical pullback of the structure sheaf. -/
theorem modulePullbackSection_eq_unitHom {T T' : Scheme.{u}} (f : T' ⟶ T)
    (M : T.Modules) (s : M.sections) :
    modulePullbackSection f M s =
      ((Scheme.Modules.pullback f).obj M).unitHomEquiv
        ((modulePullbackUnitIso f).inv ≫
          (Scheme.Modules.pullback f).map (M.unitHomEquiv.symm s)) := by
  letI := opensMapFinal f
  let N := (Scheme.Modules.pullback f).obj M
  apply (modulePushforwardSectionsEquiv f N).injective
  change (modulePushforwardSectionsEquiv f N)
    ((modulePushforwardSectionsEquiv f N).symm _) = _
  rw [Equiv.apply_symm_apply]
  change _ = SheafOfModules.pushforwardSections f.toRingCatSheafHom _
  rw [SheafOfModules.pushforwardSections_unitHomEquiv]
  have e : SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map
        ((modulePullbackUnitIso f).inv ≫
          (Scheme.Modules.pullback f).map (M.unitHomEquiv.symm s)) =
      M.unitHomEquiv.symm s ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M := by
    rw [Functor.map_comp, ← Category.assoc, unitToPushforward_inv_pullbackUnit]
    exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality
      (M.unitHomEquiv.symm s)).symm
  have e' := SheafOfModules.unitHomEquiv_comp_apply (M.unitHomEquiv.symm s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
  rw [Equiv.apply_symm_apply] at e'
  exact e'.symm.trans (congrArg (fun h => ((Scheme.Modules.pushforward f).obj N).unitHomEquiv h) e).symm

/-- The canonical free-module pullback comparison carries a pulled-back
basis section to the same basis section on the source scheme. -/
theorem splitFreeModulePullbackIso_section {T T' : Scheme.{u}} (f : T' ⟶ T)
    {X : Type u} (x : X) :
    SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).hom
        (modulePullbackSection f (splitFreeModule T X)
          (SheafOfModules.freeSection (R := T.ringCatSheaf) x)) =
      SheafOfModules.freeSection (R := T'.ringCatSheaf) x := by
  letI := opensMapFinal f
  rw [modulePullbackSection_eq_unitHom]
  rw [← SheafOfModules.unitHomEquiv_comp_apply
    ((modulePullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map
      ((splitFreeModule T X).unitHomEquiv.symm
        (SheafOfModules.freeSection (R := T.ringCatSheaf) x)))
    (splitFreeModulePullbackIso f X).hom]
  have eb := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
    (𝟙 (splitFreeModule T X)) x
  have eb0 := eb.trans (Category.comp_id _)
  change (splitFreeModule T X).unitHomEquiv.symm
    (SheafOfModules.freeSection (R := T.ringCatSheaf) x) = _ at eb0
  rw [eb0]
  rw [Category.assoc]
  have ep := SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
    f.toRingCatSheafHom x
  change (Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := T.ringCatSheaf) x) ≫
      (splitFreeModulePullbackIso f X).hom =
    (modulePullbackUnitIso f).hom ≫ SheafOfModules.ιFree (R := T'.ringCatSheaf) x at ep
  rw [ep]
  change (splitFreeModule T' X).unitHomEquiv
    ((modulePullbackUnitIso f).inv ≫ (modulePullbackUnitIso f).hom ≫
      SheafOfModules.ιFree (R := T'.ringCatSheaf) x) =
        SheafOfModules.freeSection (R := T'.ringCatSheaf) x
  rw [(modulePullbackUnitIso f).inv_hom_id_assoc]
  have eb' := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
    (𝟙 (splitFreeModule T' X)) x
  have eb'0 := eb'.trans (Category.comp_id _)
  exact congrArg ((splitFreeModule T' X).unitHomEquiv) eb'0.symm |>.trans
    ((splitFreeModule T' X).unitHomEquiv.apply_symm_apply _)

/-- Identifying source sections with sections of the pushforward commutes
with applying a module morphism; both sides have the same components on opens. -/
private theorem modulePushforwardSections_map {T T' : Scheme.{u}} (f : T' ⟶ T)
    {M N : T'.Modules} (g : M ⟶ N) (s : M.sections) :
    modulePushforwardSectionsEquiv f N (SheafOfModules.sectionsMap g s) =
      SheafOfModules.sectionsMap ((Scheme.Modules.pushforward f).map g)
        (modulePushforwardSectionsEquiv f M s) := by
  apply PresheafOfModules.sections_ext
  intro U
  rfl

/-- Pullback of actual sections is natural in module-sheaf morphisms. -/
theorem modulePullbackSection_map {T T' : Scheme.{u}} (f : T' ⟶ T)
    {M N : T.Modules} (g : M ⟶ N) (s : M.sections) :
    SheafOfModules.sectionsMap ((Scheme.Modules.pullback f).map g) (modulePullbackSection f M s) =
      modulePullbackSection f N (SheafOfModules.sectionsMap g s) := by
  apply (modulePushforwardSectionsEquiv f ((Scheme.Modules.pullback f).obj N)).injective
  rw [modulePushforwardSections_map]
  change SheafOfModules.sectionsMap _
    ((modulePushforwardSectionsEquiv f _) ((modulePushforwardSectionsEquiv f _).symm _)) =
      (modulePushforwardSectionsEquiv f _) ((modulePushforwardSectionsEquiv f _).symm _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
  exact (SheafOfModules.sectionsMap_comp (η.app M)
    ((Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map g)) s).symm.trans
      ((congrArg (fun q => SheafOfModules.sectionsMap q s) (η.naturality g).symm).trans
        (SheafOfModules.sectionsMap_comp g (η.app N) s))

/-- Actual slice-site pullback of a morphism between constant set sheaves. -/
def splitSetPullbackMap {T T' : Scheme.{u}} (f : T' ⟶ T) {X Y : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y) :
    splitSetPresheaf T' X ⟶ splitSetPresheaf T' Y :=
  Functor.whiskerLeft (Over.map f).op α

/-- On a constant input label, the pulled-back split-set map gives the
original locally constant output precomposed with the scheme morphism. -/
private theorem splitSetPullbackMap_const {T T' : Scheme.{u}} (f : T' ⟶ T) {X Y : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y) (x : X) :
    (splitSetPullbackMap f α).app (op (Over.mk (𝟙 T'))) (LocallyConstant.const T' x) =
      LocallyConstant.comap ⟨f, f.continuous⟩
        (α.app (op (Over.mk (𝟙 T))) (LocallyConstant.const T x)) := by
  let i : (Over.map f).obj (Over.mk (𝟙 T')) ⟶ Over.mk (𝟙 T) :=
    Over.homMk f (by simp)
  exact FunctorToTypes.naturality _ _ α i.op (LocallyConstant.const T x)

/-- The free-module pullback comparison preserves the section associated
to an arbitrary locally constant label. -/
theorem splitFreeModulePullbackIso_locallyConstant {T T' : Scheme.{u}} (f : T' ⟶ T)
    {X : Type u} (l : LocallyConstant T X) :
    SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).hom
        (modulePullbackSection f (splitFreeModule T X)
          (locallyConstantModuleSection (splitFreeModule T X) l
            (fun x => SheafOfModules.freeSection (R := T.ringCatSheaf) x))) =
      locallyConstantModuleSection (splitFreeModule T' X) (l.comap ⟨f, f.continuous⟩)
        (fun x => SheafOfModules.freeSection (R := T'.ringCatSheaf) x) := by
  refine (congrArg (SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).hom)
    (modulePullbackSection_locallyConstant f (splitFreeModule T X) l _)).trans ?_
  refine (locallyConstantModuleSection_map (splitFreeModulePullbackIso f X).hom
    (l.comap ⟨f, f.continuous⟩) _).trans ?_
  congr 1
  funext x
  exact splitFreeModulePullbackIso_section f x

/-- Sending a section forward along a module isomorphism and then back
along its inverse recovers the original section. -/
private theorem sectionsMap_iso_inv_hom {T : Scheme.{u}} {M N : T.Modules}
    (e : M ≅ N) (s : M.sections) :
    SheafOfModules.sectionsMap e.inv (SheafOfModules.sectionsMap e.hom s) = s :=
  (SheafOfModules.sectionsMap_comp e.hom e.inv s).symm.trans
    ((congrArg (fun h => SheafOfModules.sectionsMap h s) e.hom_inv_id).trans
      (SheafOfModules.sectionsMap_id s))

/-- Sending a section back along a module isomorphism and then forward
recovers the original section on its target. -/
private theorem sectionsMap_iso_hom_inv {T : Scheme.{u}} {M N : T.Modules}
    (e : M ≅ N) (s : N.sections) :
    SheafOfModules.sectionsMap e.hom (SheafOfModules.sectionsMap e.inv s) = s :=
  sectionsMap_iso_inv_hom e.symm s

/-- The inverse free-module pullback comparison sends a basis section
to the pullback of the basis section with the same label. -/
private theorem splitFreeModulePullbackIso_inv_section {T T' : Scheme.{u}} (f : T' ⟶ T)
    {X : Type u} (x : X) :
    SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).inv
        (SheafOfModules.freeSection (R := T'.ringCatSheaf) x) =
      modulePullbackSection f (splitFreeModule T X)
        (SheafOfModules.freeSection (R := T.ringCatSheaf) x) := by
  exact (congrArg (SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).inv)
    (splitFreeModulePullbackIso_section f x)).symm.trans
      (sectionsMap_iso_inv_hom (splitFreeModulePullbackIso f X) _)

/-- The free-module universal property evaluates a morphism at a label
by applying its section map to that label's basis section. -/
private theorem freeHomEquiv_eq_sectionsMap {T : Scheme.{u}} {X : Type u} {M : T.Modules}
    (g : splitFreeModule T X ⟶ M) (x : X) :
    M.freeHomEquiv g x = SheafOfModules.sectionsMap g
      (SheafOfModules.freeSection (R := T.ringCatSheaf) x) := by
  have e := SheafOfModules.freeHomEquiv_comp_apply (𝟙 (splitFreeModule T X)) g x
  rw [Category.id_comp g] at e
  exact e

/-- Linearization of actual constant-set sheaf morphisms commutes with
arbitrary scheme pullback. -/
theorem splitSetFreeModuleMap_pullback {T T' : Scheme.{u}} (f : T' ⟶ T) {X Y : Type u}
    (α : splitSetPresheaf T X ⟶ splitSetPresheaf T Y) :
    (Scheme.Modules.pullback f).map (splitSetFreeModuleMap T α) ≫
        (splitFreeModulePullbackIso f Y).hom =
      (splitFreeModulePullbackIso f X).hom ≫ splitSetFreeModuleMap T' (splitSetPullbackMap f α) := by
  apply (cancel_epi (splitFreeModulePullbackIso f X).inv).1
  apply (SheafOfModules.freeHomEquiv (splitFreeModule T' Y)).injective
  funext x
  rw [freeHomEquiv_eq_sectionsMap, freeHomEquiv_eq_sectionsMap]
  let bx := SheafOfModules.freeSection (R := T.ringCatSheaf) x
  let bx' := SheafOfModules.freeSection (R := T'.ringCatSheaf) x
  let out : LocallyConstant T Y := α.app (op (Over.mk (𝟙 T))) (LocallyConstant.const T x)
  let by' (y : Y) := SheafOfModules.freeSection (R := T'.ringCatSheaf) y
  change SheafOfModules.sectionsMap (splitFreeModulePullbackIso f Y).hom
      (SheafOfModules.sectionsMap ((Scheme.Modules.pullback f).map (splitSetFreeModuleMap T α))
        (SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).inv bx')) =
    SheafOfModules.sectionsMap (splitSetFreeModuleMap T' (splitSetPullbackMap f α))
      (SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).hom
        (SheafOfModules.sectionsMap (splitFreeModulePullbackIso f X).inv bx'))
  calc
    _ = SheafOfModules.sectionsMap (splitFreeModulePullbackIso f Y).hom
        (SheafOfModules.sectionsMap ((Scheme.Modules.pullback f).map (splitSetFreeModuleMap T α))
          (modulePullbackSection f (splitFreeModule T X) bx)) :=
      congrArg (fun s => SheafOfModules.sectionsMap (splitFreeModulePullbackIso f Y).hom
        (SheafOfModules.sectionsMap ((Scheme.Modules.pullback f).map (splitSetFreeModuleMap T α)) s))
        (splitFreeModulePullbackIso_inv_section f x)
    _ = SheafOfModules.sectionsMap (splitFreeModulePullbackIso f Y).hom
        (modulePullbackSection f (splitFreeModule T Y)
          (SheafOfModules.sectionsMap (splitSetFreeModuleMap T α) bx)) :=
      congrArg (SheafOfModules.sectionsMap (splitFreeModulePullbackIso f Y).hom)
        (modulePullbackSection_map f (splitSetFreeModuleMap T α) bx)
    _ = SheafOfModules.sectionsMap (splitFreeModulePullbackIso f Y).hom
        (modulePullbackSection f (splitFreeModule T Y)
          (locallyConstantModuleSection (splitFreeModule T Y) out
            (fun y => SheafOfModules.freeSection (R := T.ringCatSheaf) y))) :=
      congrArg (fun s => SheafOfModules.sectionsMap (splitFreeModulePullbackIso f Y).hom
        (modulePullbackSection f (splitFreeModule T Y) s))
        (splitSetFreeModuleMap_generator T α x)
    _ = locallyConstantModuleSection (splitFreeModule T' Y) (out.comap ⟨f, f.continuous⟩) by' :=
      splitFreeModulePullbackIso_locallyConstant f out
    _ = locallyConstantModuleSection (splitFreeModule T' Y)
        ((splitSetPullbackMap f α).app (op (Over.mk (𝟙 T'))) (LocallyConstant.const T' x)) by' :=
      congrArg (fun l => locallyConstantModuleSection (splitFreeModule T' Y) l by')
        (splitSetPullbackMap_const f α x).symm
    _ = SheafOfModules.sectionsMap (splitSetFreeModuleMap T' (splitSetPullbackMap f α)) bx' :=
      (splitSetFreeModuleMap_generator T' (splitSetPullbackMap f α) x).symm
    _ = _ := congrArg (SheafOfModules.sectionsMap (splitSetFreeModuleMap T' (splitSetPullbackMap f α)))
      (sectionsMap_iso_inv_hom (splitFreeModulePullbackIso f X).symm bx').symm

/-- The constant set as an actual fppf sheaf. -/
def splitFppfSet (T : Scheme.{u}) (X : Type u) : FppfSetCarrier T :=
  ⟨splitSetPresheaf T X, splitSetPresheaf_isSheaf T X⟩

/-- Slice pullback of a constant fppf sheaf keeps its labels. -/
def splitFppfSetPullbackIso {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (fppfTopology.overMapPullback (Type u) f).obj (splitFppfSet T X) ≅ splitFppfSet T' X :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (Iso.refl _)

/-- Ordinary local splitting data for the original fppf set sheaf. -/
structure FppfSetSplitting {T : Scheme.{u}} (D : FppfSetCarrier T) where
  cover : FppfCover.{u,u} T
  Label : cover.I₀ → Type u
  split (i : cover.I₀) :
    (fppfTopology.overMapPullback (Type u) (cover.f i)).obj D ≅
      splitFppfSet (cover.X i) (Label i)

/-- Ordinary covering and splitting data establish local splitting of the
original fppf sheaf. -/
theorem FppfSetSplitting.isLocallySplit {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) : D.IsLocallySplit :=
  ⟨s.cover, fun i => ⟨s.Label i, ⟨(sheafToPresheaf _ _).mapIso (s.split i)⟩⟩⟩

/-- The locally split property supplies ordinary covering and splitting
data, with no module or descent conclusions among its fields. -/
def FppfSetCarrier.splitting {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) : FppfSetSplitting D := by
  let cover := hD.choose
  let label (i : cover.I₀) := (hD.choose_spec i).choose
  let iso (i : cover.I₀) := ((hD.choose_spec i).choose_spec).some
  exact
    { cover := cover
      Label := label
      split := fun i => (fullyFaithfulSheafToPresheaf _ _).preimageIso (iso i) }

/-- Pulling back an original set-sheaf splitting uses the actual
slice-site composition comparison. -/
def fppfSetSplittingPullback {T U V : Scheme.{u}} {D : FppfSetCarrier T}
    {f : U ⟶ T} {X : Type u}
    (e : (fppfTopology.overMapPullback (Type u) f).obj D ≅ splitFppfSet U X)
    (g : V ⟶ U) :
    (fppfTopology.overMapPullback (Type u) (g ≫ f)).obj D ≅ splitFppfSet V X :=
  ((fppfTopology.overMapPullbackComp (Type u) g f).app D).symm ≪≫
    (fppfTopology.overMapPullback (Type u) g).mapIso e ≪≫ splitFppfSetPullbackIso g X

/-- Read a chosen splitting on any test of a cover member. -/
def FppfSetSplitting.onTest {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (fppfTopology.overMapPullback (Type u) q).obj D ≅ splitFppfSet Y (s.Label i) :=
  (fppfTopology.overMapPullbackCongr (Type u) ha.symm).app D ≪≫
    fppfSetSplittingPullback (s.split i) a

/-- The original set sheaf supplies the overlap label isomorphism. -/
def FppfSetSplitting.overlapIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    {i j : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) :
    splitFppfSet Y (s.Label i) ≅ splitFppfSet Y (s.Label j) :=
  (s.onTest q i a ha).symm ≪≫ s.onTest q j b hb

/-- Local module transitions are generated from the original splitting
comparisons, using actual sheaf-map linearization. -/
def FppfSetSplitting.moduleOverlapIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    {i j : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) :
    (Scheme.Modules.pullback a).obj (splitFreeModule (s.cover.X i) (s.Label i)) ≅
      (Scheme.Modules.pullback b).obj (splitFreeModule (s.cover.X j) (s.Label j)) :=
  splitFreeModulePullbackIso a (s.Label i) ≪≫
    splitSetFreeModuleIso Y ((sheafToPresheaf _ _).mapIso (s.overlapIso q a b ha hb)) ≪≫
      (splitFreeModulePullbackIso b (s.Label j)).symm

/-- The original set-sheaf overlap is the identity on a repeated chart. -/
theorem FppfSetSplitting.overlapIso_self {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    {i : s.cover.I₀} (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.overlapIso q a a ha ha).hom = 𝟙 _ :=
  (s.onTest q i a ha).inv_hom_id

/-- Overlap label comparisons satisfy the actual cocycle identity. -/
theorem FppfSetSplitting.overlapIso_comp {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    {i j k : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j) (c : Y ⟶ s.cover.X k)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) (hc : c ≫ s.cover.f k = q) :
    (s.overlapIso q a b ha hb).hom ≫ (s.overlapIso q b c hb hc).hom =
      (s.overlapIso q a c ha hc).hom := by
  change ((s.onTest q i a ha).inv ≫ (s.onTest q j b hb).hom) ≫
      ((s.onTest q j b hb).inv ≫ (s.onTest q k c hc).hom) = _
  rw [Category.assoc, ← Category.assoc (s.onTest q j b hb).hom,
    (s.onTest q j b hb).hom_inv_id, Category.id_comp]
  rfl

/-- The generated module overlap is the identity on a repeated chart. -/
theorem FppfSetSplitting.moduleOverlapIso_self {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    {i : s.cover.I₀} (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.moduleOverlapIso q a a ha ha).hom = 𝟙 _ := by
  let A := splitFreeModulePullbackIso a (s.Label i)
  change A.hom ≫ splitSetFreeModuleMap Y (s.overlapIso q a a ha ha).hom.val ≫ A.inv = 𝟙 _
  rw [s.overlapIso_self q a ha]
  change A.hom ≫ splitSetFreeModuleMap Y (𝟙 (splitSetPresheaf Y (s.Label i))) ≫ A.inv = 𝟙 _
  rw [splitSetFreeModuleMap_id Y (s.Label i), Category.id_comp A.inv]
  exact A.hom_inv_id

/-- Module overlap maps inherit the cocycle from the original set sheaf;
the cocycle is proved rather than supplied as module input. -/
theorem FppfSetSplitting.moduleOverlapIso_comp {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    {i j k : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j) (c : Y ⟶ s.cover.X k)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) (hc : c ≫ s.cover.f k = q) :
    (s.moduleOverlapIso q a b ha hb).hom ≫ (s.moduleOverlapIso q b c hb hc).hom =
      (s.moduleOverlapIso q a c ha hc).hom := by
  let A := splitFreeModulePullbackIso a (s.Label i)
  let B := splitFreeModulePullbackIso b (s.Label j)
  let C := splitFreeModulePullbackIso c (s.Label k)
  let α := (s.overlapIso q a b ha hb).hom.val
  let β := (s.overlapIso q b c hb hc).hom.val
  let γ := (s.overlapIso q a c ha hc).hom.val
  have e : α ≫ β = γ := congrArg Sheaf.Hom.val (s.overlapIso_comp q a b c ha hb hc)
  change (A.hom ≫ splitSetFreeModuleMap Y α ≫ B.inv) ≫
      (B.hom ≫ splitSetFreeModuleMap Y β ≫ C.inv) =
    A.hom ≫ splitSetFreeModuleMap Y γ ≫ C.inv
  simp only [Category.assoc, B.inv_hom_id_assoc]
  rw [← Category.assoc (splitSetFreeModuleMap Y α), ← splitSetFreeModuleMap_comp, e]

/-- After forgetting the sheaf condition, the forward pullback comparison
for a split fppf set is the identity on locally constant label sections. -/
private theorem splitFppfSetPullbackIso_hom_val {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (splitFppfSetPullbackIso f X).hom.val = 𝟙 (splitSetPresheaf T' X) := rfl

/-- After forgetting the sheaf condition, the inverse pullback comparison
for a split fppf set is the identity on locally constant label sections. -/
private theorem splitFppfSetPullbackIso_inv_val {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (splitFppfSetPullbackIso f X).inv.val = 𝟙 (splitSetPresheaf T' X) := rfl

/-- Restricting an overlap label map is the overlap map on the restricted test. -/
theorem FppfSetSplitting.overlapIso_pullback {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y Y' : Scheme.{u}} (q : Y ⟶ T)
    {i j : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) (g : Y' ⟶ Y) :
    splitSetPullbackMap g (s.overlapIso q a b ha hb).hom.val =
      (s.overlapIso (g ≫ q) (g ≫ a) (g ≫ b)
        ((Category.assoc g a (s.cover.f i)).trans (congrArg (g ≫ ·) ha))
        ((Category.assoc g b (s.cover.f j)).trans (congrArg (g ≫ ·) hb))).hom.val := by
  ext Z x
  dsimp [splitSetPullbackMap, FppfSetSplitting.overlapIso,
    FppfSetSplitting.onTest, fppfSetSplittingPullback]
  simp only [GrothendieckTopology.overMapPullbackComp_inv_app_val_app,
    GrothendieckTopology.overMapPullbackComp_hom_app_val_app,
    splitFppfSetPullbackIso_hom_val, splitFppfSetPullbackIso_inv_val]
  rfl

/-- The identification of sections with pushforward sections respects
composition: successive identifications agree with the composite after applying
the canonical pushforward composition comparison. -/
private theorem modulePushforwardSections_comp {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (M : V.Modules) (s : M.sections) :
    modulePushforwardSectionsEquiv (g ≫ f) M s =
      SheafOfModules.sectionsMap ((Scheme.Modules.pushforwardComp g f).hom.app M)
        (modulePushforwardSectionsEquiv f ((Scheme.Modules.pushforward g).obj M)
          (modulePushforwardSectionsEquiv g M s)) := by
  apply PresheafOfModules.sections_ext
  intro W
  rfl

/-- Actual section pullback respects the inverse composition comparison. -/
theorem modulePullbackSection_comp_inv {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (M : T.Modules) (s : M.sections) :
    SheafOfModules.sectionsMap ((Scheme.Modules.pullbackComp g f).inv.app M)
        (modulePullbackSection (g ≫ f) M s) =
      modulePullbackSection g ((Scheme.Modules.pullback f).obj M) (modulePullbackSection f M s) := by
  let P := (Scheme.Modules.pullback f).obj M
  let Q := (Scheme.Modules.pullback g).obj P
  apply (modulePushforwardSectionsEquiv (g ≫ f) Q).injective
  rw [modulePushforwardSections_map]
  rw [modulePushforwardSections_comp f g Q]
  dsimp only [P, Q]
  simp only [modulePullbackSection, Equiv.apply_symm_apply]
  rw [modulePushforwardSections_map]
  let ηf := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  let ηg := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P
  let ηfg := (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).unit.app M
  let c := (Scheme.Modules.pullbackComp g f).inv.app M
  let d := (Scheme.Modules.pushforwardComp g f).hom.app Q
  change SheafOfModules.sectionsMap ((Scheme.Modules.pushforward (g ≫ f)).map c)
      (SheafOfModules.sectionsMap ηfg s) =
    SheafOfModules.sectionsMap d (SheafOfModules.sectionsMap ((Scheme.Modules.pushforward f).map ηg)
      ((modulePushforwardSectionsEquiv f P) ((modulePushforwardSectionsEquiv f P).symm _)))
  rw [Equiv.apply_symm_apply]
  have h := pullbackComp_inv_unit f g M
  change ηfg ≫ (Scheme.Modules.pushforward (g ≫ f)).map c =
    (ηf ≫ (Scheme.Modules.pushforward f).map ηg) ≫ d at h
  exact (SheafOfModules.sectionsMap_comp ηfg ((Scheme.Modules.pushforward (g ≫ f)).map c) s).symm.trans
    ((congrArg (fun q => SheafOfModules.sectionsMap q s) h).trans
      ((SheafOfModules.sectionsMap_comp (ηf ≫ (Scheme.Modules.pushforward f).map ηg) d s).trans
        (congrArg (SheafOfModules.sectionsMap d)
          (SheafOfModules.sectionsMap_comp ηf ((Scheme.Modules.pushforward f).map ηg) s))))

/-- The free-module comparisons respect actual pullback composition. -/
theorem splitFreeModulePullbackIso_comp_inv {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (X : Type u) :
    (splitFreeModulePullbackIso (g ≫ f) X).hom =
      (Scheme.Modules.pullbackComp g f).inv.app (splitFreeModule T X) ≫
        (Scheme.Modules.pullback g).map (splitFreeModulePullbackIso f X).hom ≫
          (splitFreeModulePullbackIso g X).hom := by
  apply (cancel_epi (splitFreeModulePullbackIso (g ≫ f) X).inv).1
  apply (SheafOfModules.freeHomEquiv (splitFreeModule V X)).injective
  funext x
  rw [freeHomEquiv_eq_sectionsMap, freeHomEquiv_eq_sectionsMap]
  change SheafOfModules.sectionsMap (splitFreeModulePullbackIso (g ≫ f) X).hom
      (SheafOfModules.sectionsMap (splitFreeModulePullbackIso (g ≫ f) X).inv
        (SheafOfModules.freeSection (R := V.ringCatSheaf) x)) =
    SheafOfModules.sectionsMap (splitFreeModulePullbackIso g X).hom
      (SheafOfModules.sectionsMap ((Scheme.Modules.pullback g).map (splitFreeModulePullbackIso f X).hom)
        (SheafOfModules.sectionsMap ((Scheme.Modules.pullbackComp g f).inv.app (splitFreeModule T X))
          (SheafOfModules.sectionsMap (splitFreeModulePullbackIso (g ≫ f) X).inv
            (SheafOfModules.freeSection (R := V.ringCatSheaf) x))))
  rw [sectionsMap_iso_hom_inv (splitFreeModulePullbackIso (g ≫ f) X)]
  rw [splitFreeModulePullbackIso_inv_section (g ≫ f) x]
  rw [modulePullbackSection_comp_inv f g (splitFreeModule T X)]
  rw [modulePullbackSection_map g (splitFreeModulePullbackIso f X).hom]
  rw [splitFreeModulePullbackIso_section f x]
  exact (splitFreeModulePullbackIso_section g x).symm

/-- Factor the iterated free-module pullback comparison through the
comparison for the composite, followed by the inverse comparison on the source. -/
private theorem splitFreeModulePullbackIso_comp_factor {T U V : Scheme.{u}}
    (f : U ⟶ T) (g : V ⟶ U) (X : Type u) :
    ((Scheme.Modules.pullbackComp g f).app (splitFreeModule T X)).symm ≪≫
        (Scheme.Modules.pullback g).mapIso (splitFreeModulePullbackIso f X) =
      splitFreeModulePullbackIso (g ≫ f) X ≪≫ (splitFreeModulePullbackIso g X).symm := by
  apply Iso.ext
  have e := congrArg (fun h => h ≫ (splitFreeModulePullbackIso g X).inv)
    (splitFreeModulePullbackIso_comp_inv f g X)
  change (Scheme.Modules.pullbackComp g f).inv.app (splitFreeModule T X) ≫
      (Scheme.Modules.pullback g).map (splitFreeModulePullbackIso f X).hom =
    (splitFreeModulePullbackIso (g ≫ f) X).hom ≫ (splitFreeModulePullbackIso g X).inv
  simpa only [Category.assoc, (splitFreeModulePullbackIso g X).hom_inv_id,
    Category.comp_id] using e.symm

/-- The generated module overlaps respect pullback to every further test. -/
theorem FppfSetSplitting.moduleOverlapIso_pullback {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y Y' : Scheme.{u}} (q : Y ⟶ T)
    {i j : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) (g : Y' ⟶ Y) :
    (Scheme.Modules.pullbackComp g a).inv.app (splitFreeModule (s.cover.X i) (s.Label i)) ≫
        (Scheme.Modules.pullback g).map (s.moduleOverlapIso q a b ha hb).hom ≫
          (Scheme.Modules.pullbackComp g b).hom.app (splitFreeModule (s.cover.X j) (s.Label j)) =
      (s.moduleOverlapIso (g ≫ q) (g ≫ a) (g ≫ b)
        ((Category.assoc g a (s.cover.f i)).trans (congrArg (g ≫ ·) ha))
        ((Category.assoc g b (s.cover.f j)).trans (congrArg (g ≫ ·) hb))).hom := by
  let A := splitFreeModulePullbackIso a (s.Label i)
  let B := splitFreeModulePullbackIso b (s.Label j)
  let A' := splitFreeModulePullbackIso (g ≫ a) (s.Label i)
  let B' := splitFreeModulePullbackIso (g ≫ b) (s.Label j)
  let G₁ := splitFreeModulePullbackIso g (s.Label i)
  let G₂ := splitFreeModulePullbackIso g (s.Label j)
  let α := (s.overlapIso q a b ha hb).hom.val
  let α' := (s.overlapIso (g ≫ q) (g ≫ a) (g ≫ b)
    ((Category.assoc g a (s.cover.f i)).trans (congrArg (g ≫ ·) ha))
    ((Category.assoc g b (s.cover.f j)).trans (congrArg (g ≫ ·) hb))).hom.val
  have es : splitSetPullbackMap g α = α' := s.overlapIso_pullback q a b ha hb g
  have el := congrArg Iso.hom (splitFreeModulePullbackIso_comp_factor a g (s.Label i))
  have er := congrArg Iso.inv (splitFreeModulePullbackIso_comp_factor b g (s.Label j))
  change (Scheme.Modules.pullbackComp g a).inv.app _ ≫ (Scheme.Modules.pullback g).map A.hom =
    A'.hom ≫ G₁.inv at el
  change (Scheme.Modules.pullback g).map B.inv ≫ (Scheme.Modules.pullbackComp g b).hom.app _ =
    G₂.hom ≫ B'.inv at er
  change (Scheme.Modules.pullbackComp g a).inv.app _ ≫
      (Scheme.Modules.pullback g).map (A.hom ≫ splitSetFreeModuleMap Y α ≫ B.inv) ≫
        (Scheme.Modules.pullbackComp g b).hom.app _ = A'.hom ≫ splitSetFreeModuleMap Y' α' ≫ B'.inv
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp g a).inv.app _), el]
  simp only [Category.assoc]
  rw [er, ← Category.assoc ((Scheme.Modules.pullback g).map (splitSetFreeModuleMap Y α)),
    splitSetFreeModuleMap_pullback g α]
  dsimp only [G₁]
  simp only [Category.assoc, (splitFreeModulePullbackIso g (s.Label i)).inv_hom_id_assoc, es]

/-- Actual quasi-coherent descent data generated from a locally split
fppf set sheaf. All compatibility laws are consequences of the original
set-sheaf comparisons and of free-module pullback. -/
def FppfSetSplitting.moduleDescentData {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) : FppfModuleDescentData s.cover where
  obj i := ⟨splitFreeModule (s.cover.X i) (s.Label i), splitFreeModule_quasiCoherent _ _⟩
  hom _ q _ _ a b ha hb := ObjectProperty.homMk (s.moduleOverlapIso q a b ha hb).hom
  pullHom_hom _ _ g q q' hq _ _ a b ha hb ga gb hga hgb := by
    subst q'
    subst ga
    subst gb
    apply ObjectProperty.hom_ext
    change (Scheme.Modules.pullbackComp g a).inv.app _ ≫
        (Scheme.Modules.pullback g).map (s.moduleOverlapIso q a b ha hb).hom ≫
          (Scheme.Modules.pullbackComp g b).hom.app _ = _
    exact s.moduleOverlapIso_pullback q a b ha hb g
  hom_self _ q _ a ha := ObjectProperty.hom_ext _ (s.moduleOverlapIso_self q a ha)
  hom_comp _ q _ _ _ a b c ha hb hc :=
    ObjectProperty.hom_ext _ (s.moduleOverlapIso_comp q a b c ha hb hc)


/-- Effective fppf descent produces a quasi-coherent module from the
free modules on the original splitting labels. -/
def FppfSetSplitting.descendedModule {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) : quasiCoherentModulesPseudofunctor.obj (.mk (op T)) := by
  letI := fppfModuleComparison_isEquivalence s.cover
  exact (fppfModuleComparison s.cover).objPreimage s.moduleDescentData


/-- The descended module recovers the generated data on the original
fppf cover. This comparison is the counit of effective descent. -/
def FppfSetSplitting.descendedModuleComparison {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) :
    (fppfModuleComparison s.cover).obj s.descendedModule ≅ s.moduleDescentData := by
  letI := fppfModuleComparison_isEquivalence s.cover
  exact (fppfModuleComparison s.cover).objObjPreimageIso s.moduleDescentData

attribute [irreducible] FppfSetSplitting.descendedModule


/-- The free module on a locally split fppf set sheaf is constructed by
effective descent on an original splitting cover. -/
def freeFppfSetModule {T : Scheme.{u}} (D : FppfSetCarrier T) (hD : D.IsLocallySplit) : T.Modules :=
  (D.splitting hD).descendedModule.obj

/-- The free module produced by the original fppf splitting is quasi-coherent. -/
theorem freeFppfSetModule_quasiCoherent {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) : IsQuasiCoherentModule (freeFppfSetModule D hD) :=
  (D.splitting hD).descendedModule.property

/-- Actual pullback to an original splitting chart recovers its free module. -/
def FppfSetSplitting.descendedLocalIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (i : s.cover.I₀) :
    (Scheme.Modules.pullback (s.cover.f i)).obj s.descendedModule.obj ≅
      splitFreeModule (s.cover.X i) (s.Label i) :=
  (ObjectProperty.ι _).mapIso
    ((descentEvaluation quasiCoherentModulesPseudofunctor s.cover.f i).mapIso s.descendedModuleComparison)

end SHIGURE.StackQuantities
