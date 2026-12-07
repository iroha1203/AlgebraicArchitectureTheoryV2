import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeModePrimitiveTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.ExpandedConditionalTransport
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian

/-! # Original decoration transport over actual native coefficient maps

The parameter and witness transformation belongs to the original record data.
It acts in the fiber of a record-dependent decoration pseudofunctor. The native
map beneath it is the actual mode functor. The construction below assembles their
whole decorated-record functor and derives its readout comparison by projection.
No completed record functor or model-readout comparison is an input.
-/

universe c hc d hd j hj u b hb
noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section BaseChange

variable {C : Type c} [Category.{hc} C] {D : Type d} [Category.{hd} D]
  (F : C ⥤ D) (J : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{hj,j})

/-- Different-base projection keeps the original witness and applies only the specified native base functor. -/
private def changeBase : CoGrothendieck (F.op.toPseudoFunctor.comp J) ⥤ CoGrothendieck J where
  obj x := ⟨F.obj x.base, x.fiber⟩
  map f := ⟨F.map f.base, f.fiber⟩
  map_id x := by
    apply CoGrothendieck.Hom.ext _ _ (F.map_id x.base)
    change ((J.mapId ⟨Opposite.op (F.obj x.base)⟩).inv ≫
      J.map₂ ((F.op.toPseudoFunctor.mapId ⟨Opposite.op x.base⟩).inv)).toNatTrans.app x.fiber = _
    simp only [Cat.Hom₂.comp_app, Functor.toPseudoFunctor_mapId, eqToIso.inv,
      PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rfl
  map_comp {x y z} f g := by
    apply CoGrothendieck.Hom.ext _ _ (F.map_comp f.base g.base)
    change f.fiber ≫ (J.map (F.map f.base).op.toLoc).toFunctor.map g.fiber ≫
      ((J.mapComp (F.map g.base).op.toLoc (F.map f.base).op.toLoc).inv ≫
        J.map₂ ((F.op.toPseudoFunctor.mapComp g.base.op.toLoc f.base.op.toLoc).inv)).toNatTrans.app
          z.fiber = _
    simp only [Cat.Hom₂.comp_app, Functor.toPseudoFunctor_mapComp, eqToIso.inv,
      PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    simp only [CoGrothendieck.categoryStruct_comp_fiber, Category.assoc]

/-- The entire base projection of reindexed witnesses is the original native functor. -/
private theorem changeBase_projection :
    changeBase F J ⋙ CoGrothendieck.forget J =
      CoGrothendieck.forget (F.op.toPseudoFunctor.comp J) ⋙ F := rfl

end BaseChange

section DecoratedMap

variable {C : Type c} [Category.{hc} C] {D : Type d} [Category.{hd} D]
  (F : C ⥤ D)
  (J₁ : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{hj,j})
  (J₂ : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{hj,j})
  (parameters : J₁ ⟶ F.op.toPseudoFunctor.comp J₂)

/-- The original decorated records retain invertible comparisons of the complete witness data. -/
abbrev Records (J : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{hj,j}) := Core (CoGrothendieck J)

/-- Read the original base record without identifying distinct comparisons of its decorations. -/
def projection (J : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{hj,j}) : Records J ⥤ C :=
  Core.inclusion _ ⋙ CoGrothendieck.forget J

/-- The specified primitive witness transformation constructs the whole decorated coefficient functor. -/
def recordMap : Records J₁ ⥤ Records J₂ :=
  (CoGrothendieck.map parameters ⋙ changeBase F J₂).core

/-- The whole functor projects to the actual native coefficient functor on all original records and comparisons. -/
theorem recordMap_projection :
    recordMap F J₁ J₂ parameters ⋙ projection J₂ = projection J₁ ⋙ F := rfl

/-- The mapped record retains its original witness after applying exactly the specified parameter transformation. -/
theorem recordMap_witness (x : Records J₁) :
    ((recordMap F J₁ J₂ parameters).obj x).of.fiber =
      (parameters.app ⟨Opposite.op x.of.base⟩).toFunctor.obj x.of.fiber := rfl

/-- Every original decorated comparison retains its transported witness component. -/
theorem recordMap_comparison {x y : Records J₁} (γ : x ⟶ y) :
    ((recordMap F J₁ J₂ parameters).map γ).iso.hom.fiber =
      (parameters.app ⟨Opposite.op x.of.base⟩).toFunctor.map γ.iso.hom.fiber ≫
        (parameters.naturality γ.iso.hom.base.op.toLoc).hom.toNatTrans.app y.of.fiber := rfl

variable (extra₁ : Records J₁ → Prop) (extra₂ : Records J₂ → Prop)
  (keep : ∀ x, extra₁ x → extra₂ ((recordMap F J₁ J₂ parameters).obj x))

/-- Only the original extra predicate is restricted; model Laws and primitive preservation remain in the actual native base. -/
def admittedMap : (show ObjectProperty (Records J₁) from extra₁).FullSubcategory ⥤
    (show ObjectProperty (Records J₂) from extra₂).FullSubcategory :=
  (show ObjectProperty (Records J₂) from extra₂).lift
    ((show ObjectProperty (Records J₁) from extra₁).ι ⋙ recordMap F J₁ J₂ parameters)
    (fun x => keep x.obj x.property)

/-- Independent extra conditions do not alter the whole native base readout of a transported record. -/
theorem admittedMap_projection :
    admittedMap F J₁ J₂ parameters extra₁ extra₂ keep ⋙
      (show ObjectProperty (Records J₂) from extra₂).ι ⋙ projection J₂ =
    (show ObjectProperty (Records J₁) from extra₁).ι ⋙ projection J₁ ⋙ F := rfl

end DecoratedMap

section NativeMaps

variable {M : Type c} [Category.{hc} M] {N : Type d} [Category.{hd} N]
  (F : M ⥤ N)
  (J₁ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid M)ᵒᵖ) Cat.{hj,j})
  (J₂ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid N)ᵒᵖ) Cat.{hj,j})
  (parameters : J₁ ⟶ (mapChanges F).op.toPseudoFunctor.comp J₂)
  (extra₁ : Records J₁ → Prop) (extra₂ : Records J₂ → Prop)
  (keep : ∀ x, extra₁ x → extra₂ ((recordMap (mapChanges F) J₁ J₂ parameters).obj x))

/-- The whole native change readout is generated by projection of the independently admitted decorated records. -/
def readout : (show ObjectProperty (Records J₁) from extra₁).FullSubcategory ⥤ ChangeGroupoid M :=
  (show ObjectProperty (Records J₁) from extra₁).ι ⋙ projection J₁

/-- The native coefficient functor and primitive witness map generate the entire readout comparison. -/
def readoutComparison :
    admittedMap (mapChanges F) J₁ J₂ parameters extra₁ extra₂ keep ⋙ readout J₂ extra₂ ≅
      readout J₁ extra₁ ⋙ mapChanges F :=
  eqToIso (admittedMap_projection (mapChanges F) J₁ J₂ parameters extra₁ extra₂ keep)

/-- The semantic state of every transported independent record is the actual image of its original whole model arrow. -/
theorem mapped_whole_state (x : (show ObjectProperty (Records J₁) from extra₁).FullSubcategory) :
    ((readout J₂ extra₂).obj
      ((admittedMap (mapChanges F) J₁ J₂ parameters extra₁ extra₂ keep).obj x)).of.hom =
      F.map (((readout J₁ extra₁).obj x).of.hom) := rfl

end NativeMaps

section ActualModes

variable {k : Type u} [CommRing k]

/-- Tensor decorated coefficient transport uses actual scalar extension on every model and noninvertible state. -/
def tensorMap (P : SHIGURE.SemanticChanges.TensorTheory.Presentation k)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (J₁ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (SHIGURE.SemanticChanges.TensorTheory.Models P R))ᵒᵖ) Cat.{hj,j})
    (J₂ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (SHIGURE.SemanticChanges.TensorTheory.Models P S))ᵒᵖ) Cat.{hj,j})
    (parameters : J₁ ⟶ (mapChanges
      (SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f)).op.toPseudoFunctor.comp J₂) :=
  recordMap (mapChanges (SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f)) J₁ J₂ parameters

/-- Specified-domain decorated transport keeps the native relation, domain and whole partial-value action. -/
def specifiedMap (P : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (J₁ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (SHIGURE.SemanticChanges.TensorTheory.Specified.Models P R))ᵒᵖ) Cat.{hj,j})
    (J₂ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (SHIGURE.SemanticChanges.TensorTheory.Specified.Models P S))ᵒᵖ) Cat.{hj,j})
    (parameters : J₁ ⟶ (mapChanges
      (SHIGURE.SemanticChanges.TensorTheory.Specified.coefficientChange P f)).op.toPseudoFunctor.comp J₂) :=
  recordMap (mapChanges (SHIGURE.SemanticChanges.TensorTheory.Specified.coefficientChange P f)) J₁ J₂ parameters

/-- Copying decorated transport uses the actual sheaf coefficient restriction, with no local splitting condition on its state maps. -/
def copyingMap (T : Theory.{u}) {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X)
    (J₁ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid (CopyingTheory.Models T X))ᵒᵖ) Cat.{hj,j})
    (J₂ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid (CopyingTheory.Models T Y))ᵒᵖ) Cat.{hj,j})
    (parameters : J₁ ⟶ (mapChanges
      (SHIGURE.Copying.restrictCopyingCoefficients T f)).op.toPseudoFunctor.comp J₂) :=
  recordMap (mapChanges (SHIGURE.Copying.restrictCopyingCoefficients T f)) J₁ J₂ parameters

end ActualModes

section OriginalCoherence

variable {B : Type b} [Category.{hb} B]
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})

/-- Original parameter data, with only witness-fiber isomorphisms for units and composites.
Their native base components are the actual model family's own comparisons. -/
structure ParameterData where
  /-- Decorations may depend on the entire original native change. -/
  decoration (a : B) : Pseudofunctor (LocallyDiscrete (G.obj ⟨a⟩)ᵒᵖ) Cat.{hj,j}
  /-- The specified primitive parameter and witness transformation. -/
  map {a b : B} (f : a ⟶ b) : decoration a ⟶
    ((G.map f.toLoc).toFunctor).op.toPseudoFunctor.comp (decoration b)
  /-- The original witness unit, over the native base unit. -/
  unit (a : B) (x : Records (decoration a)) :
    ((recordMap (G.map (𝟙 a).toLoc).toFunctor _ _ (map (𝟙 a))).obj x).of.fiber ≅
      ((decoration a).map (((Cat.Hom.toNatIso (G.mapId ⟨a⟩)).app x.of.base).hom.op.toLoc)).toFunctor.obj
        x.of.fiber
  /-- The original witness compositor, over the native base compositor. -/
  comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : Records (decoration a)) :
    ((recordMap (G.map (f ≫ g).toLoc).toFunctor _ _ (map (f ≫ g))).obj x).of.fiber ≅
      ((decoration c).map (((Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).app x.of.base).hom.op.toLoc)).toFunctor.obj
        ((recordMap (G.map g.toLoc).toFunctor _ _ (map g)).obj
          ((recordMap (G.map f.toLoc).toFunctor _ _ (map f)).obj x)).of.fiber

variable {G} (D : ParameterData G)

/-- The original strong parameter map generates each raw record functor. -/
private abbrev parameterMap {a b : B} (f : a ⟶ b) :=
  recordMap (G.map f.toLoc).toFunctor (D.decoration a) (D.decoration b) (D.map f)

/-- Assemble the original witness unit with the actual native base unit. -/
private def parameterUnit (a : B) (x : Records (D.decoration a)) :
    (parameterMap D (𝟙 a)).obj x ≅ x :=
  Core.isoMk ((⟨(Cat.Hom.toNatIso (G.mapId ⟨a⟩)).app x.of.base, D.unit a x⟩ :
    TotalEndpointIso (D.decoration a) ((parameterMap D (𝟙 a)).obj x).of x.of).toIso)

/-- Assemble the original witness compositor with the actual native base compositor. -/
private def parameterComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : Records (D.decoration a)) :
    (parameterMap D (f ≫ g)).obj x ≅ (parameterMap D g).obj ((parameterMap D f).obj x) :=
  Core.isoMk ((⟨(Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).app x.of.base, D.comp f g x⟩ :
    TotalEndpointIso (D.decoration c) ((parameterMap D (f ≫ g)).obj x).of
      ((parameterMap D g).obj ((parameterMap D f).obj x)).of).toIso)

/-- Equality of complete record arrows follows from native base equality and original witness-fiber equality. -/
theorem recordHom_ext {C : Type*} [Category* C]
    {J : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{hj,j}}
    {x y : Records J} (f g : x ⟶ y)
    (base : f.iso.hom.base = g.iso.hom.base)
    (fiber : HEq f.iso.hom.fiber g.iso.hom.fiber) : f = g := by
  apply Core.hom_ext
  have rawExt {x y : CoGrothendieck J} (f g : x ⟶ y)
      (base : f.base = g.base) (fiber : HEq f.fiber g.fiber) : f = g := by
    cases f with
    | mk fb ff =>
      cases g with
      | mk gb gf =>
        cases base
        cases eq_of_heq fiber
        rfl
  exact rawExt _ _ base fiber

/-- Only the original parameter/witness coherence is specified here.
All equations compare fiber components; no model-family, readout, Law or preservation certificate is a field. -/
structure ParameterCoherence : Prop where
  /-- The specified witness unit is natural on every original decorated comparison. -/
  unit_natural (a : B) {x y : Records (D.decoration a)} (γ : x ⟶ y) :
    HEq (((parameterMap D (𝟙 a)).map γ ≫ (parameterUnit D a y).hom).iso.hom.fiber)
      (((parameterUnit D a x).hom ≫ γ).iso.hom.fiber)
  /-- The specified witness compositor is natural on every original decorated comparison. -/
  comp_natural {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
      {x y : Records (D.decoration a)} (γ : x ⟶ y) :
    HEq (((parameterMap D (f ≫ g)).map γ ≫ (parameterComp D f g y).hom).iso.hom.fiber)
      (((parameterComp D f g x).hom ≫ (parameterMap D g).map ((parameterMap D f).map γ)).iso.hom.fiber)
  /-- The original witness left triangle, with the native base triangle already fixed. -/
  left {a b : B} (f : a ⟶ b) (x : Records (D.decoration a)) :
    HEq (((parameterComp D (𝟙 a) f x).hom ≫
        (parameterMap D f).map ((parameterUnit D a x).hom)).iso.hom.fiber)
      ((eqToHom (congrArg (fun k : a ⟶ b => (parameterMap D k).obj x)
        (Category.id_comp f))).iso.hom.fiber)
  /-- The original witness right triangle, with the native base triangle already fixed. -/
  right {a b : B} (f : a ⟶ b) (x : Records (D.decoration a)) :
    HEq (((parameterComp D f (𝟙 b) x).hom ≫
        (parameterUnit D b ((parameterMap D f).obj x)).hom).iso.hom.fiber)
      ((eqToHom (congrArg (fun k : a ⟶ b => (parameterMap D k).obj x)
        (Category.comp_id f))).iso.hom.fiber)
  /-- The original parameter/witness pentagon retains the same native associativity transport. -/
  pentagon {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
      (x : Records (D.decoration a)) :
    HEq (((parameterComp D (f ≫ g) h x).hom ≫
        (parameterMap D h).map ((parameterComp D f g x).hom)).iso.hom.fiber)
      ((eqToHom (congrArg (fun k : a ⟶ d => (parameterMap D k).obj x) (Category.assoc f g h)) ≫
        (parameterComp D f (g ≫ h) x).hom ≫
          (parameterComp D g h ((parameterMap D f).obj x)).hom).iso.hom.fiber)

variable (coherent : ParameterCoherence D)

/-- The whole unit naturality is generated from native naturality and its original witness component. -/
private def parameterUnitIso (a : B) : parameterMap D (𝟙 a) ≅ 𝟭 (Records (D.decoration a)) :=
  NatIso.ofComponents (parameterUnit D a) (by
    intro x y γ
    apply recordHom_ext _ _ ?_ (coherent.unit_natural a γ)
    change (G.map (𝟙 a).toLoc).toFunctor.map γ.iso.hom.base ≫
      (Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.app y.of.base =
        (Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.app x.of.base ≫ γ.iso.hom.base
    exact (Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.naturality γ.iso.hom.base)

/-- The whole compositor naturality is generated from native naturality and its original witness component. -/
private def parameterCompIso {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    parameterMap D (f ≫ g) ≅ parameterMap D f ⋙ parameterMap D g :=
  NatIso.ofComponents (parameterComp D f g) (by
    intro x y γ
    apply recordHom_ext _ _ ?_ (coherent.comp_natural f g γ)
    change (G.map (f ≫ g).toLoc).toFunctor.map γ.iso.hom.base ≫
      (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom.app y.of.base =
        (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom.app x.of.base ≫
          (G.map g.toLoc).toFunctor.map ((G.map f.toLoc).toFunctor.map γ.iso.hom.base)
    exact (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom.naturality γ.iso.hom.base)

/-- Equality transport of generated record maps projects to the native family's equality transport. -/
private theorem parameterEqBase {a b : B} {f g : a ⟶ b} (same : f = g)
    (x : Records (D.decoration a)) :
    (eqToHom (congrArg (fun k : a ⟶ b => (parameterMap D k).obj x) same)).iso.hom.base =
      (G.map₂ (eqToHom (congrArg (fun k : a ⟶ b => k.toLoc) same))).toNatTrans.app x.of.base := by
  subst g
  simp only [eqToHom_refl, PrelaxFunctor.map₂_id]
  rfl

/-- Native left-unit coherence supplies the base part of the whole original record triangle. -/
private theorem parameterLeft (coherent : ParameterCoherence D) {a b : B} (f : a ⟶ b) (x : Records (D.decoration a)) :
    (parameterComp D (𝟙 a) f x).hom ≫ (parameterMap D f).map ((parameterUnit D a x).hom) =
      eqToHom (congrArg (fun k : a ⟶ b => (parameterMap D k).obj x) (Category.id_comp f)) := by
  apply recordHom_ext _ _ ?_ (coherent.left f x)
  rw [parameterEqBase D (Category.id_comp f) x]
  have native := congrArg (fun η => η.toNatTrans.app x.of.base) (G.map₂_left_unitor f.toLoc)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
    Category.comp_id, eqToHom_refl, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, Cat.eqToHom_app, PrelaxFunctor.map₂_eqToHom]
    using native.symm

/-- Native right-unit coherence supplies the base part of the other original record triangle. -/
private theorem parameterRight (coherent : ParameterCoherence D) {a b : B} (f : a ⟶ b) (x : Records (D.decoration a)) :
    (parameterComp D f (𝟙 b) x).hom ≫ (parameterUnit D b ((parameterMap D f).obj x)).hom =
      eqToHom (congrArg (fun k : a ⟶ b => (parameterMap D k).obj x) (Category.comp_id f)) := by
  apply recordHom_ext _ _ ?_ (coherent.right f x)
  rw [parameterEqBase D (Category.comp_id f) x]
  have native := congrArg (fun η => η.toNatTrans.app x.of.base) (G.map₂_right_unitor f.toLoc)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
    Category.comp_id, eqToHom_refl, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, Cat.eqToHom_app, PrelaxFunctor.map₂_eqToHom]
    using native.symm

/-- Native associativity supplies the base part of the original parameter/witness pentagon. -/
private theorem parameterPentagon (coherent : ParameterCoherence D) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (x : Records (D.decoration a)) :
    (parameterComp D (f ≫ g) h x).hom ≫ (parameterMap D h).map ((parameterComp D f g x).hom) =
      eqToHom (congrArg (fun k : a ⟶ d => (parameterMap D k).obj x) (Category.assoc f g h)) ≫
        (parameterComp D f (g ≫ h) x).hom ≫
          (parameterComp D g h ((parameterMap D f).obj x)).hom := by
  apply recordHom_ext _ _ ?_ (coherent.pentagon f g h x)
  change (G.mapComp (f ≫ g).toLoc h.toLoc).hom.toNatTrans.app x.of.base ≫
    (G.map h.toLoc).toFunctor.map ((G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.of.base) =
      (eqToHom (congrArg (fun k : a ⟶ d => (parameterMap D k).obj x)
        (Category.assoc f g h))).iso.hom.base ≫
        (G.mapComp f.toLoc (g ≫ h).toLoc).hom.toNatTrans.app x.of.base ≫
          (G.mapComp g.toLoc h.toLoc).hom.toNatTrans.app ((G.map f.toLoc).toFunctor.obj x.of.base)
  rw [parameterEqBase D (Category.assoc f g h) x]
  have native := congrArg (fun η => η.toNatTrans.app x.of.base)
    (G.map₂_associator f.toLoc g.toLoc h.toLoc)
  have pasted := congrArg (fun q => q ≫
    (G.mapComp f.toLoc (g ≫ h).toLoc).hom.toNatTrans.app x.of.base ≫
      (G.mapComp g.toLoc h.toLoc).hom.toNatTrans.app ((G.map f.toLoc).toFunctor.obj x.of.base)) native
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Category.assoc, eqToHom_refl, Category.id_comp,
    Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
    Quiver.Hom.comp_toLoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, Cat.eqToHom_app,
    PrelaxFunctor.map₂_eqToHom] at pasted
  simp only [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app, Quiver.Hom.comp_toLoc]
  have normalized := pasted.symm
  have remove := congrArg
    (fun q => (G.mapComp (f ≫ g).toLoc h.toLoc).hom.toNatTrans.app x.of.base ≫ q)
    (CategoryTheory.Category.comp_id
      ((G.map h.toLoc).toFunctor.map ((G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.of.base))).symm
  exact remove.trans normalized

/-- Equality transport of generated functors evaluates to the original object equality transport. -/
private theorem parameterEqApp {a b : B} {f g : a ⟶ b} (same : f = g)
    (x : Records (D.decoration a)) :
    (eqToHom (congrArg (fun k : a ⟶ b => (parameterMap D k).toCatHom) same)).toNatTrans.app x =
      eqToHom (congrArg (fun k : a ⟶ b => (parameterMap D k).obj x) same) := by
  subst g
  simp

/-- The whole record family is generated from native coefficients and the original witness maps and coherence. -/
def recordFamily : Pseudofunctor (LocallyDiscrete B) Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun a => Cat.of (Records (D.decoration a)))
    (fun f => (parameterMap D f).toCatHom)
    (fun a => Cat.Hom.isoMk (parameterUnitIso D coherent a))
    (fun f g => Cat.Hom.isoMk (parameterCompIso D coherent f g))
    (by
      intro a b c d f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      rw [parameterEqApp D (Category.assoc f g h) x]
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.associator_hom_app, eqToHom_refl, Category.id_comp]
      have law := parameterPentagon D coherent f g h x
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (fun q => q ≫ (parameterComp D g h ((parameterMap D f).obj x)).inv ≫
          (parameterComp D f (g ≫ h) x).inv) law)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      rw [parameterEqApp D (Category.id_comp f) x]
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
        eqToHom_refl, Category.comp_id]
      exact parameterLeft D coherent f x)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      rw [parameterEqApp D (Category.comp_id f) x]
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
        eqToHom_refl, Category.comp_id]
      exact parameterRight D coherent f x)

/-- The actual whole native readout comparison is generated by projection, including its unit and compositor. -/
def familyReadout : FamilyComparison (recordFamily D coherent) G where
  app a := projection (D.decoration a)
  naturality f := eqToIso (recordMap_projection (G.map f.toLoc).toFunctor _ _ (D.map f))
  unit a x := by
    change 𝟙 _ ≫ (G.mapId ⟨a⟩).hom.toNatTrans.app x.of.base =
      (G.mapId ⟨a⟩).hom.toNatTrans.app x.of.base
    exact Category.id_comp _
  composition f g x := by
    change 𝟙 _ ≫ (G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.of.base =
      (G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.of.base ≫ 𝟙 _ ≫
        (G.map g.toLoc).toFunctor.map (𝟙 _)
    rw [(G.map g.toLoc).toFunctor.map_id, Category.id_comp]
    let a := (G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.of.base
    exact ((congrArg (fun q => a ≫ q) (CategoryTheory.Category.id_comp (𝟙 _))).trans
      (CategoryTheory.Category.comp_id a)).symm

variable (extra : ∀ a, Records (D.decoration a) → Prop)
  (keep : ∀ {a b : B} (f : a ⟶ b) x, extra a x → extra b ((parameterMap D f).obj x))

/-- The remaining predicate is exactly the original independent extra condition on each complete record. -/
def extraProperty : (recordFamily D coherent).ObjectProperty where
  prop a := extra a.as

/-- The original extra-rule closure constructs the restricted family; native Laws and primitive preservation are already retained by its base. -/
private theorem extraPropertyClosed
    (keep : ∀ {a b : B} (f : a ⟶ b) x, extra a x → extra b ((parameterMap D f).obj x)) : (extraProperty D coherent extra).IsClosedUnderMapObj :=
  ⟨fun h f => keep f.as _ h⟩

/-- Admitted records form the independent full subcategory, with the generated whole coefficient action. -/
abbrev admittedFamily :=
  letI := extraPropertyClosed D coherent extra keep
  (extraProperty D coherent extra).fullsubcategory

/-- Forgetting only the original extra test gives the actual whole native Φ comparison. -/
def admittedReadout : FamilyComparison (admittedFamily D coherent extra keep) G := by
  letI := extraPropertyClosed D coherent extra keep
  exact (PrimitiveCoefficientReadoutTransport.forgetLaws (extraProperty D coherent extra)).comp
    (familyReadout D coherent)

end OriginalCoherence

section ConditionalFamilies

variable {B : Type b} [Category.{hb} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  (D : ParameterData (changeFamily F)) (coherent : ParameterCoherence D)
  (extra : ∀ a, Records (D.decoration a) → Prop)
  (keep : ∀ {a b : B} (f : a ⟶ b) x, extra a x → extra b ((parameterMap D f).obj x))

/-- The admitted decorated fibers retain all original invertible comparisons, including witness loops. -/
local instance admittedFiberGroupoid (a : B) :
    IsGroupoid ((admittedFamily D coherent extra keep).obj ⟨a⟩) :=
  inferInstanceAs (IsGroupoid ((show ObjectProperty (Records (D.decoration a)) from extra a).FullSubcategory))

variable (side : EndpointChoice)
  (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily F))
  (E : B ⥤ Type u) (V : Subfunctor E)
  (ev : FamilyComparison (endpointChangeFamily (admittedFamily D coherent extra keep)
    (modelComparisonFamily F) ((admittedReadout D coherent extra keep).comp (side.family F))
      (fixedModelPoint fixed)) (discreteValueFamily E))

/-- Construction 8.8 is applied to the generated actual Φ on every independently admitted decorated record. -/
abbrev conditionalFamily := semanticConditionalRecordFamily
  (admittedFamily D coherent extra keep) (admittedReadout D coherent extra keep) side fixed E V ev

/-- Both strictification stages use the same generated actual readout and the same full endpoint-dependent evaluation. -/
def strictEquivalence (a : B) := strictConditionalRecordEquivalence
  (admittedFamily D coherent extra keep) (admittedReadout D coherent extra keep) side fixed E V ev a

/-- Strict transport retains the actual native unit, compositor and every original parameter comparison. -/
abbrev strictFamily := strictConditionalFamily
  (admittedFamily D coherent extra keep) (admittedReadout D coherent extra keep) side fixed E V ev

/-- Strict evaluation is pseudonatural for the generated whole decorated action. -/
def strictEvaluation := strictConditionalEvaluation
  (admittedFamily D coherent extra keep) (admittedReadout D coherent extra keep) side fixed E V ev

/-- Restoration is pseudonatural for the same actual model and parameter coherence. -/
def strictRestoration := strictConditionalRestoration
  (admittedFamily D coherent extra keep) (admittedReadout D coherent extra keep) side fixed E V ev

/-- Every independent solution restores its entire original admitted decorated record. -/
theorem strictRestoration_record (a : B)
    (x : (conditionalFamily F D coherent extra keep side fixed E V ev).obj ⟨a⟩) :
    (((strictRestoration F D coherent extra keep side fixed E V ev).app a).obj x).fst.obj.fst.fst =
      x.fst.fst := rfl

/-- The transported identification is exactly the original native and parameter comparison pasted with the supplied α. -/
theorem conditionalAlpha_transport {a b : B} (f : a ⟶ b)
    (x : (conditionalFamily F D coherent extra keep side fixed E V ev).obj ⟨a⟩) :
    (((conditionalFamily F D coherent extra keep side fixed E V ev).map f.toLoc).toFunctor.obj x).fst.iso =
      (((admittedReadout D coherent extra keep).comp (side.family F)).naturality f).app x.fst.fst ≪≫
        ((modelComparisonFamily F).map f.toLoc).toFunctor.mapIso x.fst.iso ≪≫
          (((fixedModelPoint fixed).naturality f).app x.fst.snd).symm := rfl

/-- Every coefficient or context change retains the original selected value and its subfunctor witness. -/
theorem conditionalValue_transport {a b : B} (f : a ⟶ b)
    (x : (conditionalFamily F D coherent extra keep side fixed E V ev).obj ⟨a⟩) :
    (((conditionalFamily F D coherent extra keep side fixed E V ev).map f.toLoc).toFunctor.obj x).snd.as.val =
      E.map f x.snd.as.val := rfl

/-- All conditional comparisons expose the original witness component over the actual native comparison square. -/
def conditionalWitnessComparison {a : B}
    {x y : (conditionalFamily F D coherent extra keep side fixed E V ev).obj ⟨a⟩} (γ : x ⟶ y) :=
  γ.fst.fst.hom.iso.hom.fiber

end ConditionalFamilies

section TotalLift

variable {I : Type d} [Category.{hd} I]

/-- Lift a modification through the existing inclusions of model fibers. -/
private def totalModification {A C : TheorySemantics.{d,hd,c,hc} I}
    {α β : A ⟶ C} (m : α ⟶ β) : CoGrothendieck.map α ⟶ CoGrothendieck.map β where
  app x := (CoGrothendieck.ι C x.base).map
    ((m.as.app ⟨Opposite.op x.base⟩).toNatTrans.app x.fiber)
  naturality {x y} h := by
    let ex := (m.as.app ⟨Opposite.op x.base⟩).toNatTrans.app x.fiber
    let ey := (m.as.app ⟨Opposite.op y.base⟩).toNatTrans.app y.fiber
    have square : ex ≫ ((CoGrothendieck.map β).map h).fiber =
        ((CoGrothendieck.map α).map h).fiber ≫ (C.map h.base.op.toLoc).toFunctor.map ey := by
      have natural := congrArg (fun η => η.toNatTrans.app y.fiber) (m.as.naturality h.base.op.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at natural
      have valueNatural := (m.as.app ⟨Opposite.op x.base⟩).toNatTrans.naturality h.fiber
      change ex ≫ (β.app ⟨Opposite.op x.base⟩).toFunctor.map h.fiber ≫
        (β.naturality h.base.op.toLoc).hom.toNatTrans.app y.fiber =
          ((α.app ⟨Opposite.op x.base⟩).toFunctor.map h.fiber ≫
            (α.naturality h.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫ _
      rw [← reassoc_of% valueNatural, Category.assoc, natural]
    exact (NativeRuleRecords.vertical_square C h.base ex ey
      ((CoGrothendieck.map α).map h).fiber ((CoGrothendieck.map β).map h).fiber square).symm

/-- The lift preserves vertical composition of the original model modifications. -/
def totalHomMap (A C : TheorySemantics.{d,hd,c,hc} I) :
    (A ⟶ C) ⥤ (TotalCategory A ⥤ TotalCategory C) where
  obj α := CoGrothendieck.map α
  map m := totalModification m
  map_id α := by
    apply NatTrans.ext
    funext x
    change (CoGrothendieck.ι C x.base).map (𝟙 _) = 𝟙 _
    exact (CoGrothendieck.ι C x.base).map_id _
  map_comp m n := by
    apply NatTrans.ext
    funext x
    change (CoGrothendieck.ι C x.base).map (_ ≫ _) =
      (CoGrothendieck.ι C x.base).map _ ≫ (CoGrothendieck.ι C x.base).map _
    exact (CoGrothendieck.ι C x.base).map_comp _ _

/-- Actual strong theory transport commutes with each original vertical model map. -/
private theorem totalMap_inclusion {A C : TheorySemantics.{d,hd,c,hc} I}
    (α : A ⟶ C) (i : I) {x y : A.obj ⟨Opposite.op i⟩} (h : x ⟶ y) :
    (CoGrothendieck.map α).map ((CoGrothendieck.ι A i).map h) =
      (CoGrothendieck.ι C i).map ((α.app ⟨Opposite.op i⟩).toFunctor.map h) := by
  refine CoGrothendieck.Hom.ext (F := C)
    (a := (⟨i, (α.app ⟨Opposite.op i⟩).toFunctor.obj x⟩ : TotalCategory C))
    (b := (⟨i, (α.app ⟨Opposite.op i⟩).toFunctor.obj y⟩ : TotalCategory C))
    ((CoGrothendieck.map α).map ((CoGrothendieck.ι A i).map h))
    ((CoGrothendieck.ι C i).map ((α.app ⟨Opposite.op i⟩).toFunctor.map h)) rfl ?_
  simp [CoGrothendieck.map, CoGrothendieck.ι, StrongTrans.naturality_id_hom_app,
    Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor, ← Category.assoc,
    ← Functor.map_comp, -Cat.Hom₂.comp_app]
  rw [Category.assoc h,
    Cat.Hom.inv_hom_id_toNatTrans_app (A.mapId ⟨Opposite.op i⟩) y]
  simp only [Cat.Hom.id_toFunctor, CategoryTheory.Functor.id_obj]
  rw [CategoryTheory.Category.comp_id h]

/-- Object evaluation of a composed native change reads the same original theory and successive model images. -/
private theorem totalMap_comp_obj {A C D : TheorySemantics.{d,hd,c,hc} I}
    (α : A ⟶ C) (β : C ⟶ D) (x : TotalCategory A) :
    (CoGrothendieck.map (α ≫ β)).obj x =
      (CoGrothendieck.map β).obj ((CoGrothendieck.map α).obj x) := rfl

/-- The private total lift is used only to transport the already constructed native mode families. -/
def totalLift : Pseudofunctor (TheorySemantics.{d,hd,c,hc} I) Cat where
  obj A := Cat.of (TotalCategory A)
  map α := (CoGrothendieck.map α).toCatHom
  map₂ m := (totalModification m).toCatHom₂
  map₂_id α := by
    exact congrArg NatTrans.toCatHom₂ ((totalHomMap _ _).map_id α)
  map₂_comp m n := by
    exact congrArg NatTrans.toCatHom₂ ((totalHomMap _ _).map_comp m n)
  mapId A := eqToIso (congrArg Functor.toCatHom (CoGrothendieck.map_id_eq A))
  mapComp α β := eqToIso (congrArg Functor.toCatHom (CoGrothendieck.map_comp_eq α β))
  map₂_whisker_left α := by
    intro β γ m
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simp only [eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.eqToHom_app, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  map₂_whisker_right m β := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simp only [eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
      Cat.eqToHom_app, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (totalMap_inclusion β x.base _).symm
  map₂_associator {A C D E} α β γ := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simp only [eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.associator_hom_app, Cat.eqToHom_app,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [((CoGrothendieck.map γ).toCatHom.toFunctor).map_id]
    simp only [Functor.toCatHom, Cat.Hom.comp_toFunctor,
      CategoryTheory.Functor.comp_obj, totalMap_comp_obj]
    rw [CategoryTheory.Category.id_comp]
    change (CoGrothendieck.ι E x.base).map
      (𝟙 ((γ.app ⟨Opposite.op x.base⟩).toFunctor.obj
        ((β.app ⟨Opposite.op x.base⟩).toFunctor.obj
          ((α.app ⟨Opposite.op x.base⟩).toFunctor.obj x.fiber)))) = 𝟙 _
    exact (CoGrothendieck.ι E x.base).map_id _
  map₂_left_unitor {A C} α := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simp only [eqToIso.hom, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.eqToHom_app, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [((CoGrothendieck.map α).toCatHom.toFunctor).map_id]
    change (CoGrothendieck.ι C x.base).map
      (𝟙 ((α.app ⟨Opposite.op x.base⟩).toFunctor.obj x.fiber)) = 𝟙 _
    exact (CoGrothendieck.ι C x.base).map_id _
  map₂_right_unitor {A C} α := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simp only [eqToIso.hom, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.rightUnitor_hom_app, Cat.eqToHom_app, eqToHom_refl, Category.id_comp, Category.comp_id]
    change (CoGrothendieck.ι C x.base).map
      (𝟙 ((α.app ⟨Opposite.op x.base⟩).toFunctor.obj x.fiber)) = 𝟙 _
    exact (CoGrothendieck.ι C x.base).map_id _

end TotalLift

section TotalNativeMaps

variable {B : Type b} [Category.{hb} B] {I : Type d} [Category.{hd} I]
  (F : CoefficientTheoryFamily.{b,d,hb,hd,hc,c} B I)

/-- The whole native coefficient family, with its original model modifications lifted to total arrows. -/
def totalCoefficientFamily : Pseudofunctor (LocallyDiscrete B) Cat := F.comp totalLift

/-- All original theory translations change coefficients by the actual strong native coefficient map. -/
def totalCoefficientMap {a b : B} (f : a ⟶ b) :
    TotalCategory (F.obj ⟨a⟩) ⥤ TotalCategory (F.obj ⟨b⟩) :=
  CoGrothendieck.map (F.map f.toLoc)

/-- Every total object retains its original theory and its actual coefficient-extended model. -/
theorem totalCoefficientMap_obj {a b : B} (f : a ⟶ b) (x : TotalCategory (F.obj ⟨a⟩)) :
    (totalCoefficientMap F f).obj x =
      ⟨x.base, (F.coefficientChange f x.base).obj x.fiber⟩ := rfl

/-- The entire original state changes coefficients and appends precisely the original native interchange χ. -/
theorem totalCoefficientMap_state {a b : B} (f : a ⟶ b)
    {x y : TotalCategory (F.obj ⟨a⟩)} (h : x ⟶ y) :
    ((totalCoefficientMap F f).map h).fiber =
      (F.coefficientChange f x.base).map h.fiber ≫ (F.interchange f h.base).hom.app y.fiber := rfl

end TotalNativeMaps

section TotalMapComparison

variable {I : Type d} [Category.{hd} I]

/-- Transport the entire native total functor only after fixing its source and target rows. -/
private theorem totalMap_heq {F F' G G' : TheorySemantics.{d,hd,c,hc} I}
    (source : F = F') (target : G = G') (α : F ⟶ G) (β : F' ⟶ G')
    (same : HEq α β) : HEq (CoGrothendieck.map α) (CoGrothendieck.map β) := by
  cases source
  cases target
  cases eq_of_heq same
  rfl

end TotalMapComparison

section ActualTotalFamilies

variable (k : Type u) [CommRing k]

/-- The completed tensor rows retain every original presentation and typed polynomial program. -/
def tensorCoefficientTheory : CoefficientTheoryFamily (CommAlgCat.{u} k)
    (SHIGURE.SemanticChanges.TensorTheory.Presentation k) :=
  (SHIGURE.SemanticChanges.TensorTheory.tensorRows k).assemble
    SHIGURE.SemanticChanges.TensorTheory.tensorUnitNatural
    SHIGURE.SemanticChanges.TensorTheory.tensorCompNatural

/-- Actual tensor models and all translated native states use the completed multilinear model rows. -/
def tensorTotalFamily := totalCoefficientFamily (tensorCoefficientTheory k)

/-- The completed specified-domain rows keep the original domain diagrams and required tensor Laws. -/
def specifiedCoefficientTheory : CoefficientTheoryFamily (CommAlgCat.{u} k)
    (SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k) :=
  (SHIGURE.SemanticChanges.TensorTheory.Specified.tensorRows k).assemble
    SHIGURE.SemanticChanges.TensorTheory.Specified.tensorUnitNatural
    SHIGURE.SemanticChanges.TensorTheory.Specified.tensorCompNatural

/-- Actual specified-domain models retain all submodule, domain and partial-value maps in their coefficient family. -/
def specifiedTotalFamily := totalCoefficientFamily (specifiedCoefficientTheory k)

/-- The completed copying rows retain every original theory and interpretation. -/
def copyingCoefficientTheory : CoefficientTheoryFamily AlgebraicGeometry.Scheme.{u}ᵒᵖ Theory.{u} :=
  CopyingTheory.copyingRows.{u}.assemble CopyingTheory.copyingUnitNatural CopyingTheory.copyingCompNatural

/-- Actual copying models retain local splitting of endpoints and every independent native sheaf state. -/
def copyingTotalFamily := totalCoefficientFamily copyingCoefficientTheory.{u}

end ActualTotalFamilies

section CopyingPrimitiveRecords

/-- The original copying words and all five primitive preservation clauses construct a total native state. -/
def copyingPrimitiveState {S T : Theory.{u}} {X : AlgebraicGeometry.Scheme.{u}}
    (i : Interpretation S T) (A : CopyingTheory.Models S X) (B : CopyingTheory.Models T X)
    (H : CopyingTheory.PrimitiveModelMap i A B) :
    (⟨S, A⟩ : TotalCategory (copyingCoefficientTheory.obj ⟨Opposite.op X⟩)) ⟶ ⟨T, B⟩ :=
  ⟨Theory.ofInterpretation i, H.toModelHom⟩

/-- Reading the actual total arrow restores the entire original five-clause primitive state. -/
theorem copyingPrimitiveState_read {S T : Theory.{u}} {X : AlgebraicGeometry.Scheme.{u}}
    (i : Interpretation S T) (A : CopyingTheory.Models S X) (B : CopyingTheory.Models T X)
    (H : CopyingTheory.PrimitiveModelMap i A B) :
    CopyingTheory.PrimitiveModelMap.ofModelHom (copyingPrimitiveState i A B H).fiber = H :=
  CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom H

/-- Every original carrier sheaf morphism remains the state of the same copying change. -/
theorem copyingPrimitiveState_onSort {S T : Theory.{u}} {X : AlgebraicGeometry.Scheme.{u}}
    (i : Interpretation S T) (A : CopyingTheory.Models S X) (B : CopyingTheory.Models T X)
    (H : CopyingTheory.PrimitiveModelMap i A B) (s : S.signature.SortType) :
    (copyingPrimitiveState i A B H).fiber.hom.onSort s = H.val s := rfl

/-- Identify the entire coefficient functor before projecting any concrete endpoint or sheaf state. -/
theorem copyingCoefficientMap_native {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) :
    totalCoefficientMap copyingCoefficientTheory f.op =
      CoGrothendieck.map (CopyingTheory.copyingRows.change f.op) := rfl

/-- The actual copying rows read their whole native interchange before any model is substituted. -/
theorem copyingCoefficientMap_interchange {S T : Theory.{u}} (i : Interpretation S T)
    {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) :
    CoefficientTheoryFamily.interchange copyingCoefficientTheory f.op (Theory.ofInterpretation i) =
      CopyingTheory.interchange i f :=
  CopyingTheory.copyingRows.readInterchange CopyingTheory.copyingUnitNatural
    CopyingTheory.copyingCompNatural f.op (Theory.ofInterpretation i)

end CopyingPrimitiveRecords

namespace CopyingPrimitiveGate

open SHIGURE.SemanticChanges.CopyingPrimitiveExamples
open SHIGURE.SemanticChanges.PrimitiveComparisonExamples

/-- Independently lawful sheaf endpoints and their original noninjective state form a native total change. -/
def positiveState := copyingPrimitiveState (Interpretation.identity theory)
  (endpoint true true) (endpoint false false) positive

/-- The constructed whole state retains the fixed value-sort identity of the original primitive test. -/
theorem positiveState_fixes_value : positiveState.fiber.hom.onSort true = 𝟙 _ :=
  positive_fixes_value

/-- The same actual state remains noninjective on the original native state sections. -/
theorem positiveState_not_injective :
    ¬ Function.Injective ((positiveState.fiber.hom.onSort false).val.app
      (Opposite.op (CategoryTheory.Over.mk (𝟙 base)))) := positive_state_not_injective

/-- Actual coefficient transport acts on that entire original change, including its native interchange. -/
def coefficientPositive {Y : AlgebraicGeometry.Scheme} (f : Y ⟶ base) :=
  (totalCoefficientMap copyingCoefficientTheory f.op).map positiveState

/-- The original positive state reads through the completely abstract native-family state formula. -/
theorem coefficientPositive_read {Y : AlgebraicGeometry.Scheme} (f : Y ⟶ base) :
    (coefficientPositive f).fiber =
      (CoefficientTheoryFamily.coefficientChange copyingCoefficientTheory f.op theory).map
        positiveState.fiber ≫
      (CoefficientTheoryFamily.interchange copyingCoefficientTheory f.op positiveState.base).hom.app
        (endpoint false false) :=
  totalCoefficientMap_state copyingCoefficientTheory f.op positiveState

/-- The original independently lawful negative endpoints still reject the identity sheaf state. -/
theorem identity_rejected :
    ¬ CopyingTheory.TranslatedPreserves (Interpretation.identity theory)
      (endpoint false true) (endpoint false false)
      (fun _s => SHIGURE.Copying.constantCarrierMap base (id : Bool → Bool)) :=
  identity_domain_fails

/-- No primitive record with the rejected carrier family can enter the total-state constructor. -/
theorem no_identity_primitive_state
    (H : CopyingTheory.PrimitiveModelMap (Interpretation.identity theory)
      (endpoint false true) (endpoint false false)) :
    H.val ≠ (fun _s => SHIGURE.Copying.constantCarrierMap base (id : Bool → Bool)) := by
  intro same
  apply identity_rejected
  exact same ▸ H.property

end CopyingPrimitiveGate

section SetPrimitiveRecords

variable {B : Type b} [Category.{hb} B]

/-- Every original set model and theory-changing state belongs to the native constant coefficient family. -/
def setTotalFamily := totalCoefficientFamily (setCoefficientFamily B)

/-- Independently tested carrier functions generate their actual whole Part I total arrow. -/
def setPrimitiveState {S T : Theory.{u}} (i : Interpretation S T)
    (A : Model S) (Z : Model T) (H : CarrierMaps i A Z)
    (pres : PrimitivePreserves i A Z H) :
    (⟨S, A⟩ : TotalModel) ⟶ ⟨T, Z⟩ :=
  ⟨Theory.ofInterpretation i, pres.toModelHom⟩

/-- The entire sorted carrier family is recovered from the constructed native state. -/
theorem setPrimitiveState_onSort {S T : Theory.{u}} (i : Interpretation S T)
    (A : Model S) (Z : Model T) (H : CarrierMaps i A Z)
    (pres : PrimitivePreserves i A Z H) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (setPrimitiveState i A Z H pres).fiber.hom.onSort s x = H s x := rfl

/-- Primitive reconstruction recovers all native set arrows at the same given representative. -/
theorem setPrimitiveState_read {S T : Theory.{u}} (i : Interpretation S T)
    (A : Model S) (Z : Model T) (H : PrimitiveModelMap i A Z) :
    PrimitiveModelMap.ofModelHom
      (setPrimitiveState i A Z H.onSort H.preserves).fiber = H :=
  PrimitiveModelMap.ofModelHom_toModelHom H

end SetPrimitiveRecords

section NativePrimitiveRecords

variable {k : Type u} [CommRing k]

/-- The original tensor program and independently tested linear state construct their actual total arrow. -/
def tensorPrimitiveState {P Q : SHIGURE.SemanticChanges.TensorTheory.Presentation k}
    (i : SHIGURE.SemanticChanges.TensorTheory.Interpretation P Q) {R : CommAlgCat.{u} k}
    (A : SHIGURE.SemanticChanges.TensorTheory.Models P R)
    (B : SHIGURE.SemanticChanges.TensorTheory.Models Q R)
    (H : ∀ s, A.obj.carrier s →ₗ[R]
      ((SHIGURE.SemanticChanges.TensorTheory.modelPullback i R).obj B).obj.carrier s)
    (pres : NativeModePrimitiveTransport.Tensor.Preserves A
      ((SHIGURE.SemanticChanges.TensorTheory.modelPullback i R).obj B) H) :
    (⟨P, A⟩ : TotalCategory ((tensorCoefficientTheory k).obj ⟨R⟩)) ⟶ ⟨Q, B⟩ :=
  ⟨i.arrow, NativeModePrimitiveTransport.Tensor.modelMap H pres⟩

/-- The entire original raw linear family is read from its actual total state. -/
theorem tensorPrimitiveState_onSort {P Q : SHIGURE.SemanticChanges.TensorTheory.Presentation k}
    (i : SHIGURE.SemanticChanges.TensorTheory.Interpretation P Q) {R : CommAlgCat.{u} k}
    (A : SHIGURE.SemanticChanges.TensorTheory.Models P R)
    (B : SHIGURE.SemanticChanges.TensorTheory.Models Q R)
    (H : ∀ s, A.obj.carrier s →ₗ[R]
      ((SHIGURE.SemanticChanges.TensorTheory.modelPullback i R).obj B).obj.carrier s)
    (pres : NativeModePrimitiveTransport.Tensor.Preserves A
      ((SHIGURE.SemanticChanges.TensorTheory.modelPullback i R).obj B) H) (s : P.signature.SortType) :
    (tensorPrimitiveState i A B H pres).fiber.hom.onSort s = H s := rfl

/-- Every original witness object stays at the total change built from its actual primitive tests. -/
def tensorPrimitiveRecord {P Q : SHIGURE.SemanticChanges.TensorTheory.Presentation k}
    (i : SHIGURE.SemanticChanges.TensorTheory.Interpretation P Q) {R : CommAlgCat.{u} k}
    (A : SHIGURE.SemanticChanges.TensorTheory.Models P R)
    (B : SHIGURE.SemanticChanges.TensorTheory.Models Q R)
    (H : ∀ s, A.obj.carrier s →ₗ[R]
      ((SHIGURE.SemanticChanges.TensorTheory.modelPullback i R).obj B).obj.carrier s)
    (pres : NativeModePrimitiveTransport.Tensor.Preserves A
      ((SHIGURE.SemanticChanges.TensorTheory.modelPullback i R).obj B) H)
    (J : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (TotalCategory ((tensorCoefficientTheory k).obj ⟨R⟩)))ᵒᵖ) Cat.{hj,j})
    (w : J.obj ⟨Opposite.op (change _ (tensorPrimitiveState i A B H pres))⟩) : Records J :=
  ⟨⟨change _ (tensorPrimitiveState i A B H pres), w⟩⟩

/-- The specified-domain linear state and all of its original extra clauses construct a whole total arrow. -/
def specifiedPrimitiveState {P Q : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k}
    (i : SHIGURE.SemanticChanges.TensorTheory.Specified.Interpretation P Q)
    {R : CommAlgCat.{u} k}
    (A : SHIGURE.SemanticChanges.TensorTheory.Specified.Models P R)
    (B : SHIGURE.SemanticChanges.TensorTheory.Specified.Models Q R)
    (H : TensorDomainStructure.LinearArrow A.obj
      ((SHIGURE.SemanticChanges.TensorTheory.Specified.pullback i R).obj B).obj) :
    (⟨P, A⟩ : TotalCategory ((specifiedCoefficientTheory k).obj ⟨R⟩)) ⟶ ⟨Q, B⟩ :=
  ⟨i.arrow, NativeModePrimitiveTransport.Specified.modelMap H⟩

/-- Reading the whole specified total state restores its complete original primitive linear arrow. -/
theorem specifiedPrimitiveState_read {P Q : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k}
    (i : SHIGURE.SemanticChanges.TensorTheory.Specified.Interpretation P Q)
    {R : CommAlgCat.{u} k}
    (A : SHIGURE.SemanticChanges.TensorTheory.Specified.Models P R)
    (B : SHIGURE.SemanticChanges.TensorTheory.Specified.Models Q R)
    (H : TensorDomainStructure.LinearArrow A.obj
      ((SHIGURE.SemanticChanges.TensorTheory.Specified.pullback i R).obj B).obj) :
    TensorDomainStructure.readLinearArrow (specifiedPrimitiveState i A B H).fiber.hom = H :=
  NativeModePrimitiveTransport.Specified.read_modelMap H

/-- Every tensor state at the fixed original program is reconstructed from its complete raw linear family. -/
theorem tensorPrimitiveState_read {P Q : SHIGURE.SemanticChanges.TensorTheory.Presentation k}
    (i : SHIGURE.SemanticChanges.TensorTheory.Interpretation P Q) {R : CommAlgCat.{u} k}
    (A : SHIGURE.SemanticChanges.TensorTheory.Models P R)
    (B : SHIGURE.SemanticChanges.TensorTheory.Models Q R)
    (h : A ⟶ (SHIGURE.SemanticChanges.TensorTheory.modelPullback i R).obj B) :
    (tensorPrimitiveState i A B h.hom.onSort
      (NativeModePrimitiveTransport.Tensor.readPreserves h)).fiber = h :=
  NativeModePrimitiveTransport.Tensor.modelMap_read h

end NativePrimitiveRecords


section OriginalWitnessRecords

/-- The original set witness remains over the actual total state constructed from all primitive equations. -/
def setPrimitiveRecord {S T : Theory.{u}} (i : Interpretation S T)
    (A : Model S) (B : Model T) (H : CarrierMaps i A B) (pres : PrimitivePreserves i A B H)
    (J : Pseudofunctor (LocallyDiscrete (ChangeGroupoid TotalModel.{u})ᵒᵖ) Cat.{hj,j})
    (w : J.obj ⟨Opposite.op (change _ (setPrimitiveState i A B H pres))⟩) : Records J :=
  ⟨⟨change _ (setPrimitiveState i A B H pres), w⟩⟩

/-- The set record retains exactly its independently supplied decoration witness. -/
theorem setPrimitiveRecord_witness {S T : Theory.{u}} (i : Interpretation S T)
    (A : Model S) (B : Model T) (H : CarrierMaps i A B) (pres : PrimitivePreserves i A B H)
    (J : Pseudofunctor (LocallyDiscrete (ChangeGroupoid TotalModel.{u})ᵒᵖ) Cat.{hj,j})
    (w : J.obj ⟨Opposite.op (change _ (setPrimitiveState i A B H pres))⟩) :
    (setPrimitiveRecord i A B H pres J w).of.fiber = w := rfl

/-- The original specified-domain witness sits over the whole raw linear arrow, including all partial values. -/
def specifiedPrimitiveRecord {k : Type u} [CommRing k]
    {P Q : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k}
    (i : SHIGURE.SemanticChanges.TensorTheory.Specified.Interpretation P Q)
    {R : CommAlgCat.{u} k}
    (A : SHIGURE.SemanticChanges.TensorTheory.Specified.Models P R)
    (B : SHIGURE.SemanticChanges.TensorTheory.Specified.Models Q R)
    (H : TensorDomainStructure.LinearArrow A.obj
      ((SHIGURE.SemanticChanges.TensorTheory.Specified.pullback i R).obj B).obj)
    (J : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (TotalCategory ((specifiedCoefficientTheory k).obj ⟨R⟩)))ᵒᵖ) Cat.{hj,j})
    (w : J.obj ⟨Opposite.op (change _ (specifiedPrimitiveState i A B H))⟩) : Records J :=
  ⟨⟨change _ (specifiedPrimitiveState i A B H), w⟩⟩

/-- The copying witness remains over the same five-clause sheaf state, without an injectivity requirement. -/
def copyingPrimitiveRecord {S T : Theory.{u}} {X : AlgebraicGeometry.Scheme.{u}}
    (i : Interpretation S T) (A : CopyingTheory.Models S X) (B : CopyingTheory.Models T X)
    (H : CopyingTheory.PrimitiveModelMap i A B)
    (J : Pseudofunctor (LocallyDiscrete (ChangeGroupoid
      (TotalCategory (copyingCoefficientTheory.obj ⟨Opposite.op X⟩)))ᵒᵖ) Cat.{hj,j})
    (w : J.obj ⟨Opposite.op (change _ (copyingPrimitiveState i A B H))⟩) : Records J :=
  ⟨⟨change _ (copyingPrimitiveState i A B H), w⟩⟩

end OriginalWitnessRecords

section NativeContextFamilies

variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]

/-- All supported set contexts retain every selected model and original representative arrow. -/
def setContextTotalFamily (D : SetTheory.ChosenInterpretations.{u} K) :=
  totalCoefficientFamily D.contextCoefficientFamily

/-- The entire set-context model row is the original selected-model row before taking its total category. -/
theorem setContextTotalFamily_row (D : SetTheory.ChosenInterpretations.{u} K)
    (U : D.ClosedContextFamily) :
    D.contextCoefficientFamily.obj ⟨Opposite.op U⟩ = (D.models U).toPseudoFunctor' := rfl

/-- Whole context functors agree after explicitly identifying their native source and target rows. -/
theorem setContextTotalMap (D : SetTheory.ChosenInterpretations.{u} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    HEq (totalCoefficientMap D.contextCoefficientFamily (homOfLE inside).op)
      (D.contextModelRestriction inside) := by
  apply totalMap_heq (setContextTotalFamily_row D V) (setContextTotalFamily_row D U)
  rfl

/-- All supported tensor contexts retain the originally specified identification, unit and composition trees. -/
def tensorContextTotalFamily {D : SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k K}
    (A : SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications D) (R : CommAlgCat.{u} k) :=
  totalCoefficientFamily (SHIGURE.SemanticChanges.TensorTheory.chosenContextFamily A R)

/-- The whole tensor-context total functor is the native restriction on all theory-changing states. -/
theorem tensorContextTotalMap {D : SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k K}
    (A : SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications D)
    {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A}
    (inside : U ≤ V) (R : CommAlgCat.{u} k) :
    totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.chosenContextFamily A R)
      (homOfLE inside).op =
      SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside R := rfl

/-- All supported specified-domain contexts retain the complete native relation and partial-value diagrams. -/
def specifiedContextTotalFamily (D : SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextInterpretations k K)
    (R : CommAlgCat.{u} k) :=
  totalCoefficientFamily (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextFamily D R)

/-- Every specified-domain total state uses the original selected declaration reduct. -/
theorem specifiedContextTotalMap (D : SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextInterpretations k K)
    {U V : D.ContextFamily} (inside : U ≤ V) (R : CommAlgCat.{u} k) :
    totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextFamily D R)
      (homOfLE inside).op =
      SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside R := rfl

/-- At each scheme the full copying context family keeps native sheaf models and arbitrary states. -/
def copyingContextTotalFamily (D : SetTheory.ChosenInterpretations.{u} K)
    (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :=
  totalCoefficientFamily (D.copyingContextFamilyAt R)

/-- The entire copying-context model row is fixed before applying any total-state projection. -/
theorem copyingContextTotalFamily_row (D : SetTheory.ChosenInterpretations.{u} K)
    (U : D.ClosedContextFamily) (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
    (D.copyingContextFamilyAt R).obj ⟨Opposite.op U⟩ = (D.copyingModels U R).toPseudoFunctor' := rfl

/-- The entire copying-context functor agrees with the native sheaf reduct after whole-row transport. -/
theorem copyingContextTotalMap (D : SetTheory.ChosenInterpretations.{u} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
    HEq (totalCoefficientMap (D.copyingContextFamilyAt R) (homOfLE inside).op)
      (D.copyingContextModelRestriction inside R) := by
  apply totalMap_heq (copyingContextTotalFamily_row D V R) (copyingContextTotalFamily_row D U R)
  rfl

end NativeContextFamilies

section TensorContextScalar

open CategoryTheory.Bicategory

variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  {D : SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k K}
  (A : SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications D)

/-- The actual context/scalar modification is built componentwise from the original native coefficient square. -/
def tensorContextScalarModification
    {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (SHIGURE.SemanticChanges.TensorTheory.chosenContextChange A inside R ≫
      ((SHIGURE.SemanticChanges.TensorTheory.tensorRows k).reindex
        (SHIGURE.SemanticChanges.TensorTheory.restrictedTheoryFunctor A U).op).change f) ≅
    (((SHIGURE.SemanticChanges.TensorTheory.tensorRows k).reindex
        (SHIGURE.SemanticChanges.TensorTheory.restrictedTheoryFunctor A V).op).change f ≫
      SHIGURE.SemanticChanges.TensorTheory.chosenContextChange A inside S) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun i => eqToIso (Cat.ext
      (SHIGURE.SemanticChanges.TensorTheory.Context.coefficientSquare (inside i.as.unop) f)))
    (by
      intro i m h
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        SHIGURE.SemanticChanges.TensorTheory.chosenContextChange, TheoryRows.change,
        Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- Lift the native modification to the entire category, before specializing any model, state or witness. -/
def tensorContextScalarChi
    {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside R ⋙
      totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily A U) f ≅
    totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily A V) f ⋙
      SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside S :=
  (CoGrothendieck.mapCompIso _ _).symm ≪≫
    (totalHomMap _ _).mapIso (tensorContextScalarModification A inside f) ≪≫
      CoGrothendieck.mapCompIso _ _

end TensorContextScalar

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
