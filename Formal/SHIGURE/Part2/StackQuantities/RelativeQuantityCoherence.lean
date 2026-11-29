import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackCompositionComparison

/-! # Coherence of the actual quantity pullback comparisons

Identity and composition are properties of the comparisons constructed from
the original primitive carriers and written syntax. The tensor and cokernel
diagram lemmas below keep these calculations independent of descent choices.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent

universe u

/-- Pulling back a module hom along the identity reads the same hom
when its source and value comparisons are the actual identity constraints. -/
theorem moduleHomPullback_id {X : Scheme.{u}} {M N : X.Modules} (q : M ⟶ N)
    (eM : (Scheme.Modules.pullback (𝟙 X)).obj M ≅ M)
    (eN : (Scheme.Modules.pullback (𝟙 X)).obj N ≅ N)
    (hM : eM.hom = (Scheme.Modules.pullbackId X).hom.app M)
    (hN : eN.hom = (Scheme.Modules.pullbackId X).hom.app N) :
    eM.inv ≫ (Scheme.Modules.pullback (𝟙 X)).map q ≫ eN.hom = q := by
  apply (cancel_epi eM.hom).1
  simp only [Iso.hom_inv_id_assoc]
  rw [hM, hN]
  exact (Scheme.Modules.pullbackId X).hom.naturality q

/-- The original source/value comparisons transport module homs through
two pullbacks exactly as through their composite. -/
theorem moduleHomPullback_comp {X₀ X₁ X₂ : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    {M₂ N₂ : X₂.Modules} {M₁ N₁ : X₁.Modules} {M₀ N₀ : X₀.Modules} (q : M₂ ⟶ N₂)
    (e₂ : (Scheme.Modules.pullback g).obj M₂ ≅ M₁)
    (e₁ : (Scheme.Modules.pullback f).obj M₁ ≅ M₀)
    (e : (Scheme.Modules.pullback (f ≫ g)).obj M₂ ≅ M₀)
    (u₂ : (Scheme.Modules.pullback g).obj N₂ ≅ N₁)
    (u₁ : (Scheme.Modules.pullback f).obj N₁ ≅ N₀)
    (u : (Scheme.Modules.pullback (f ≫ g)).obj N₂ ≅ N₀)
    (hM : e.hom = (Scheme.Modules.pullbackComp f g).inv.app M₂ ≫
      (Scheme.Modules.pullback f).map e₂.hom ≫ e₁.hom)
    (hN : (Scheme.Modules.pullback f).map u₂.hom ≫ u₁.hom =
      (Scheme.Modules.pullbackComp f g).hom.app N₂ ≫ u.hom) :
    e.inv ≫ (Scheme.Modules.pullback (f ≫ g)).map q ≫ u.hom =
      e₁.inv ≫ (Scheme.Modules.pullback f).map
        (e₂.inv ≫ (Scheme.Modules.pullback g).map q ≫ u₂.hom) ≫ u₁.hom := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  let K := Scheme.Modules.pullback (f ≫ g)
  let C := Scheme.Modules.pullbackComp f g
  have he : e = (C.app M₂).symm ≪≫ F.mapIso e₂ ≪≫ e₁ := by
    apply Iso.ext
    exact hM
  have square : C.hom.app M₂ ≫ K.map q ≫ u.hom =
      F.map (G.map q) ≫ F.map u₂.hom ≫ u₁.hom := by
    rw [← Category.assoc, ← C.hom.naturality, Category.assoc, ← hN]
    rfl
  rw [he]
  change (e₁.inv ≫ F.map e₂.inv ≫ C.hom.app M₂) ≫ K.map q ≫ u.hom = _
  calc
    _ = e₁.inv ≫ F.map e₂.inv ≫ F.map (G.map q) ≫ F.map u₂.hom ≫ u₁.hom := by
      simp only [Category.assoc]
      rw [square]
    _ = _ := by
      rw [F.map_comp, F.map_comp]
      simp only [Category.assoc]
      rfl

/-- Unit-valued homs restrict through the original Cartesian module
comparison and the actual unit-module pullback comparison. -/
def ModuleOnStackData.restrictUnitHom {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (cartesian : E.IsCartesian)
    {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (q : E.module T ⟶ unitModule T.base) : E.module T' ⟶ unitModule T'.base := by
  letI := cartesian f
  exact (asIso (E.transition f)).inv ≫ (Scheme.Modules.pullback f.base).map q ≫
    (RealizationFamilies.unitModulePullbackIso f.base).hom

/-- Identity restriction reads back the same unit-valued hom. -/
theorem ModuleOnStackData.restrictUnitHom_id {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (cartesian : E.IsCartesian) (coherent : E.IsCoherent)
    (T : CoGrothendieck F) (q : E.module T ⟶ unitModule T.base) :
    E.restrictUnitHom cartesian (𝟙 T) q = q := by
  letI := cartesian (𝟙 T)
  exact moduleHomPullback_id q (asIso (E.transition (𝟙 T)))
    (RealizationFamilies.unitModulePullbackIso (𝟙 T.base)) (coherent.1 T)
    (RealizationFamilies.unitModulePullbackIso_id T.base)

/-- Restricting a unit-valued hom twice uses exactly the original
module-family composition law and the canonical unit comparison. -/
theorem ModuleOnStackData.restrictUnitHom_comp {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (cartesian : E.IsCartesian) (coherent : E.IsCoherent)
    {T₀ T₁ T₂ : CoGrothendieck F} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (q : E.module T₂ ⟶ unitModule T₂.base) :
    E.restrictUnitHom cartesian (f ≫ g) q =
      E.restrictUnitHom cartesian f (E.restrictUnitHom cartesian g q) := by
  letI := cartesian f
  letI := cartesian g
  letI := cartesian (f ≫ g)
  exact moduleHomPullback_comp f.base g.base q
    (asIso (E.transition g)) (asIso (E.transition f)) (asIso (E.transition (f ≫ g)))
    (RealizationFamilies.unitModulePullbackIso g.base)
    (RealizationFamilies.unitModulePullbackIso f.base)
    (RealizationFamilies.unitModulePullbackIso (f.base ≫ g.base))
    (coherent.2 f g) (RealizationFamilies.unitModulePullbackIso_comp g.base f.base)

/-- Composition laws for two factor transitions imply the composition
law for their tensor transition. The direct pullback tensor map equals
the inverse pullback composition constraint followed by the two successive
tensor transitions, using pullback coherence and naturality. -/
private theorem tensorTransition_comp {X₀ X₁ X₂ : Scheme.{u}}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (M₂ N₂ : X₂.Modules) (M₁ N₁ : X₁.Modules) (M₀ N₀ : X₀.Modules)
    (a₂ : (Scheme.Modules.pullback g).obj M₂ ⟶ M₁)
    (b₂ : (Scheme.Modules.pullback g).obj N₂ ⟶ N₁)
    (a₁ : (Scheme.Modules.pullback f).obj M₁ ⟶ M₀)
    (b₁ : (Scheme.Modules.pullback f).obj N₁ ⟶ N₀)
    (a : (Scheme.Modules.pullback (f ≫ g)).obj M₂ ⟶ M₀)
    (b : (Scheme.Modules.pullback (f ≫ g)).obj N₂ ⟶ N₀)
    (ha : a = (Scheme.Modules.pullbackComp f g).inv.app M₂ ≫
      (Scheme.Modules.pullback f).map a₂ ≫ a₁)
    (hb : b = (Scheme.Modules.pullbackComp f g).inv.app N₂ ≫
      (Scheme.Modules.pullback f).map b₂ ≫ b₁) :
    pullbackTensorMap (f ≫ g) M₂ N₂ ≫ tensorModuleMap a b =
      (Scheme.Modules.pullbackComp f g).inv.app (tensorModule M₂ N₂) ≫
        (Scheme.Modules.pullback f).map (pullbackTensorMap g M₂ N₂ ≫ tensorModuleMap a₂ b₂) ≫
          pullbackTensorMap f M₁ N₁ ≫ tensorModuleMap a₁ b₁ := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  have factor : tensorModuleMap a b =
      tensorModuleMap ((Scheme.Modules.pullbackComp f g).inv.app M₂)
        ((Scheme.Modules.pullbackComp f g).inv.app N₂) ≫
          tensorModuleMap (F.map a₂) (F.map b₂) ≫ tensorModuleMap a₁ b₁ := by
    rw [ha, hb, tensorModuleMap_comp, tensorModuleMap_comp]
  have naturality : pullbackTensorMap f (G.obj M₂) (G.obj N₂) ≫
        tensorModuleMap (F.map a₂) (F.map b₂) ≫ tensorModuleMap a₁ b₁ =
      F.map (tensorModuleMap a₂ b₂) ≫ pullbackTensorMap f M₁ N₁ ≫ tensorModuleMap a₁ b₁ := by
    rw [← Category.assoc, ← pullbackTensorMap_naturality, Category.assoc]
  calc
    _ = (pullbackTensorMap (f ≫ g) M₂ N₂ ≫
        tensorModuleMap ((Scheme.Modules.pullbackComp f g).inv.app M₂)
          ((Scheme.Modules.pullbackComp f g).inv.app N₂)) ≫
        tensorModuleMap (F.map a₂) (F.map b₂) ≫ tensorModuleMap a₁ b₁ := by
      rw [factor]
      simp only [Category.assoc]
    _ = ((Scheme.Modules.pullbackComp f g).inv.app (tensorModule M₂ N₂) ≫
        F.map (pullbackTensorMap g M₂ N₂) ≫
          pullbackTensorMap f (G.obj M₂) (G.obj N₂)) ≫
        tensorModuleMap (F.map a₂) (F.map b₂) ≫ tensorModuleMap a₁ b₁ := by
      rw [pullbackTensorMap_comp_inv]
    _ = (Scheme.Modules.pullbackComp f g).inv.app (tensorModule M₂ N₂) ≫
        F.map (pullbackTensorMap g M₂ N₂) ≫ F.map (tensorModuleMap a₂ b₂) ≫
          pullbackTensorMap f M₁ N₁ ≫ tensorModuleMap a₁ b₁ := by
      simp only [Category.assoc]
      rw [naturality]
    _ = _ := by
      rw [F.map_comp]
      simp only [Category.assoc]

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}

/-- The original Cartesian set-carrier arrow, regarded as its actual iso. -/
def PrimitiveStructureOnStack.setTransitionIso (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (j : B.SetSort) :
    (fppfTopology.overMapPullback (Type u) f.base).obj (B.setCarrier T j) ≅ B.setCarrier T' j := by
  letI := admissible.2 f j
  exact asIso (B.setTransition f j)

/-- The forward arrow of the isomorphism associated to an admissible
set transition is precisely the supplied carrier transition. Thus using
the isomorphism preserves its original structural map. -/
@[simp] theorem PrimitiveStructureOnStack.setTransitionIso_hom (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (j : B.SetSort) : (B.setTransitionIso admissible f j).hom = B.setTransition f j := rfl

/-- Its identity comparison is the original slice-site pullback identity. -/
theorem PrimitiveStructureOnStack.setTransitionIso_id (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (coherent : B.SetTransitionsCoherent)
    (T : CoGrothendieck F) (j : B.SetSort) :
    B.setTransitionIso admissible (𝟙 T) j =
      (fppfTopology.overMapPullbackId (Type u) T.base).app (B.setCarrier T j) := by
  apply Iso.ext
  exact coherent.1 T j

/-- Composition retains the original slice-site inverse composition
constraint and the two original structural arrows. -/
theorem PrimitiveStructureOnStack.setTransitionIso_comp (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (coherent : B.SetTransitionsCoherent)
    {T₀ T₁ T₂ : CoGrothendieck F} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (j : B.SetSort) :
    B.setTransitionIso admissible (f ≫ g) j =
      ((fppfTopology.overMapPullbackComp (Type u) f.base g.base).app (B.setCarrier T₂ j)).symm ≪≫
        (fppfTopology.overMapPullback (Type u) f.base).mapIso (B.setTransitionIso admissible g j) ≪≫
          B.setTransitionIso admissible f j := by
  apply Iso.ext
  exact coherent.2 f g j

/-- Transport of the sheafified free module along three successive set
isomorphisms equals the three successive free-module transports. This
expands the composite while retaining the indicated local splitting
proof at every intermediate carrier. -/
private theorem freeIso_comp_three {T : Scheme.{u}} (D₀ D₁ D₂ D₃ : FppfSetCarrier T)
    (h₀ : D₀.IsLocallySplit) (h₁ : D₁.IsLocallySplit)
    (h₂ : D₂.IsLocallySplit) (h₃ : D₃.IsLocallySplit)
    (e₁ : D₀ ≅ D₁) (e₂ : D₁ ≅ D₂) (e₃ : D₂ ≅ D₃) :
    freeFppfSetModuleIso D₀ D₃ h₀ h₃ (e₁ ≪≫ e₂ ≪≫ e₃) =
      freeFppfSetModuleIso D₀ D₁ h₀ h₁ e₁ ≪≫
        freeFppfSetModuleIso D₁ D₂ h₁ h₂ e₂ ≪≫ freeFppfSetModuleIso D₂ D₃ h₂ h₃ e₃ := by
  rw [freeFppfSetModuleIso_comp, freeFppfSetModuleIso_comp]

/-- Restrict one original written quantity type. Only the local splitting
proofs on its two tests are used; no global atlas is an extra input. -/
def PrimitiveStructureOnStack.quantityTypeRestrict (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (q : originalQuantityTypeSheaf B p T hD ⟶ unitModule T.base) :
    originalQuantityTypeSheaf B p T' hD' ⟶ unitModule T'.base :=
  (B.quantityTypePullbackIso admissible preserves compatible f hD hD' p).inv ≫
    (Scheme.Modules.pullback f.base).map q ≫ (RealizationFamilies.unitModulePullbackIso f.base).hom

/-- Identity coherence for the free-set constructors extends to every
written linear input by induction. Unit and primitive modules supply
their identity constraints, and coproduct and tensor comparisons preserve
the identity calculation. -/
private theorem typeTransition_identity_of_free (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hfree : ∀ j, B.typeTransition admissible (𝟙 T) hD hD (.freeSet j) =
      (Scheme.Modules.pullbackId T.base).hom.app
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD (.freeSet j)))
    (p : LinearInputType B.ModuleSort B.SetSort) :
    B.typeTransition admissible (𝟙 T) hD hD p =
      (Scheme.Modules.pullbackId T.base).hom.app
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p) := by
  classical
  let A := fun p => linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p
  let G := Scheme.Modules.pullback (𝟙 T.base)
  induction p with
  | scalar => exact RealizationFamilies.unitModulePullbackIso_id T.base
  | module s => exact (admissible.1 s).2.2.1 T
  | freeSet j => exact hfree j
  | sum I p ih =>
      change inv (sigmaComparison G (fun i => A (p i))) ≫
        Limits.Sigma.map (fun i => B.typeTransition admissible (𝟙 T) hD hD (p i)) =
          (Scheme.Modules.pullbackId T.base).hom.app (∐ fun i => A (p i))
      simp_rw [ih]
      exact coproductTransition_id G (Scheme.Modules.pullbackId T.base) (fun i => A (p i))
  | tensor p q hp hq =>
      change pullbackTensorMap (𝟙 T.base) (A p) (A q) ≫
        tensorModuleMap (B.typeTransition admissible (𝟙 T) hD hD p)
          (B.typeTransition admissible (𝟙 T) hD hD q) =
            (Scheme.Modules.pullbackId T.base).hom.app (tensorModule (A p) (A q))
      rw [hp, hq]
      exact pullbackTensorMap_id (A p) (A q)

/-- Composition coherence for free-set inputs extends inductively to
all written linear inputs. Sums use the coproduct composition calculation
and tensors use the tensor calculation, with the inverse pullback
composition constraint preceding the two successive transitions. -/
private theorem typeTransition_composition_of_free (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) {T₀ T₁ T₂ : CoGrothendieck F}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (hD₀ : ∀ j, (B.setCarrier T₀ j).IsLocallySplit)
    (hD₁ : ∀ j, (B.setCarrier T₁ j).IsLocallySplit)
    (hD₂ : ∀ j, (B.setCarrier T₂ j).IsLocallySplit)
    (hfree : ∀ j, B.typeTransition admissible (f ≫ g) hD₂ hD₀ (.freeSet j) =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app
          (linearTypeSheaf (fun s => (B.moduleCarrier s).module T₂) (B.setCarrier T₂) hD₂ (.freeSet j)) ≫
        (Scheme.Modules.pullback f.base).map (B.typeTransition admissible g hD₂ hD₁ (.freeSet j)) ≫
          B.typeTransition admissible f hD₁ hD₀ (.freeSet j))
    (p : LinearInputType B.ModuleSort B.SetSort) :
    B.typeTransition admissible (f ≫ g) hD₂ hD₀ p =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app
          (linearTypeSheaf (fun s => (B.moduleCarrier s).module T₂) (B.setCarrier T₂) hD₂ p) ≫
        (Scheme.Modules.pullback f.base).map (B.typeTransition admissible g hD₂ hD₁ p) ≫
          B.typeTransition admissible f hD₁ hD₀ p := by
  classical
  let A₂ := fun p => linearTypeSheaf (fun s => (B.moduleCarrier s).module T₂) (B.setCarrier T₂) hD₂ p
  let A₁ := fun p => linearTypeSheaf (fun s => (B.moduleCarrier s).module T₁) (B.setCarrier T₁) hD₁ p
  let A₀ := fun p => linearTypeSheaf (fun s => (B.moduleCarrier s).module T₀) (B.setCarrier T₀) hD₀ p
  let G := Scheme.Modules.pullback g.base
  let H := Scheme.Modules.pullback f.base
  let K := Scheme.Modules.pullback (f.base ≫ g.base)
  let τ₂ := fun p => B.typeTransition admissible g hD₂ hD₁ p
  let τ₁ := fun p => B.typeTransition admissible f hD₁ hD₀ p
  let τ := fun p => B.typeTransition admissible (f ≫ g) hD₂ hD₀ p
  induction p with
  | scalar =>
      change (RealizationFamilies.unitModulePullbackIso (f.base ≫ g.base)).hom =
        (Scheme.Modules.pullbackComp f.base g.base).inv.app (unitModule T₂.base) ≫
          H.map (RealizationFamilies.unitModulePullbackIso g.base).hom ≫
            (RealizationFamilies.unitModulePullbackIso f.base).hom
      rw [RealizationFamilies.unitModulePullbackIso_comp]
      simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  | module s => exact (admissible.1 s).2.2.2 f g
  | freeSet j => exact hfree j
  | sum I p ih =>
      exact coproductTransition_comp G H K (Scheme.Modules.pullbackComp f.base g.base)
        (fun i => A₂ (p i)) (fun i => A₁ (p i)) (fun i => A₀ (p i))
        (fun i => τ₂ (p i)) (fun i => τ₁ (p i)) (fun i => τ (p i)) ih
  | tensor p q hp hq =>
      exact tensorTransition_comp f.base g.base (A₂ p) (A₂ q) (A₁ p) (A₁ q) (A₀ p) (A₀ q)
        (τ₂ p) (τ₂ q) (τ₁ p) (τ₁ q) (τ p) (τ q) hp hq

/-- The quantity-type comparison along an identity is the canonical
module pullback identity once this holds for its generators. Compatibility
with the cokernel projection and cancellation of its pullback determine
the comparison on the relation quotient. -/
private theorem quantityTypePullback_identity_of_generators (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (h : B.typeTransition admissible (𝟙 T) hD hD p.generators =
      (Scheme.Modules.pullbackId T.base).hom.app
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p.generators)) :
    (B.quantityTypePullbackIso admissible preserves compatible (𝟙 T) hD hD p).hom =
      (Scheme.Modules.pullbackId T.base).hom.app (originalQuantityTypeSheaf B p T hD) := by
  exact quotientTransition_id (Scheme.Modules.pullback (𝟙 T.base)) (Scheme.Modules.pullbackId T.base)
    (cokernel.π (B.sheafLinearExpression T hD p.differential)) _ _
    (B.quantityTypePullbackIso_π admissible preserves compatible (𝟙 T) hD hD p) h

/-- A composition law on the generator sheaf forces the corresponding
law on the quantity-type cokernel. The projection squares identify the
direct comparison with the inverse pullback composition constraint
followed by the two successive quantity comparisons. -/
private theorem quantityTypePullback_composition_of_generators (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) {T₀ T₁ T₂ : CoGrothendieck F}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (hD₀ : ∀ j, (B.setCarrier T₀ j).IsLocallySplit)
    (hD₁ : ∀ j, (B.setCarrier T₁ j).IsLocallySplit)
    (hD₂ : ∀ j, (B.setCarrier T₂ j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (h : B.typeTransition admissible (f ≫ g) hD₂ hD₀ p.generators =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app
          (linearTypeSheaf (fun s => (B.moduleCarrier s).module T₂) (B.setCarrier T₂) hD₂ p.generators) ≫
        (Scheme.Modules.pullback f.base).map (B.typeTransition admissible g hD₂ hD₁ p.generators) ≫
          B.typeTransition admissible f hD₁ hD₀ p.generators) :
    (B.quantityTypePullbackIso admissible preserves compatible (f ≫ g) hD₂ hD₀ p).hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (originalQuantityTypeSheaf B p T₂ hD₂) ≫
        (Scheme.Modules.pullback f.base).map
          (B.quantityTypePullbackIso admissible preserves compatible g hD₂ hD₁ p).hom ≫
            (B.quantityTypePullbackIso admissible preserves compatible f hD₁ hD₀ p).hom := by
  exact quotientTransition_comp (Scheme.Modules.pullback g.base) (Scheme.Modules.pullback f.base)
    (Scheme.Modules.pullback (f.base ≫ g.base)) (Scheme.Modules.pullbackComp f.base g.base)
    (cokernel.π (B.sheafLinearExpression T₂ hD₂ p.differential))
    (cokernel.π (B.sheafLinearExpression T₁ hD₁ p.differential))
    (cokernel.π (B.sheafLinearExpression T₀ hD₀ p.differential)) _ _ _ _ _ _
    (B.quantityTypePullbackIso_π admissible preserves compatible g hD₂ hD₁ p)
    (B.quantityTypePullbackIso_π admissible preserves compatible f hD₁ hD₀ p)
    (B.quantityTypePullbackIso_π admissible preserves compatible (f ≫ g) hD₂ hD₀ p) h

/-- Identity and composition laws for every input transition give those
laws for the quantity module family. They first descend through each
relation cokernel and then pass to the coproduct indexed by the declared
quantities, using the atlas to supply locally split carriers. -/
private theorem quantitySheaf_coherent_of_input {B : PrimitiveStructureOnStack F k}
    (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid)
    (hid : ∀ (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
      (p : LinearInputType B.ModuleSort B.SetSort),
      B.typeTransition valid.1 (𝟙 T) hD hD p =
        (Scheme.Modules.pullbackId T.base).hom.app
          (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p))
    (hcomp : ∀ {T₀ T₁ T₂ : CoGrothendieck F} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
      (hD₀ : ∀ j, (B.setCarrier T₀ j).IsLocallySplit)
      (hD₁ : ∀ j, (B.setCarrier T₁ j).IsLocallySplit)
      (hD₂ : ∀ j, (B.setCarrier T₂ j).IsLocallySplit)
      (p : LinearInputType B.ModuleSort B.SetSort),
      B.typeTransition valid.1 (f ≫ g) hD₂ hD₀ p =
        (Scheme.Modules.pullbackComp f.base g.base).inv.app
            (linearTypeSheaf (fun s => (B.moduleCarrier s).module T₂) (B.setCarrier T₂) hD₂ p) ≫
          (Scheme.Modules.pullback f.base).map (B.typeTransition valid.1 g hD₂ hD₁ p) ≫
            B.typeTransition valid.1 f hD₁ hD₀ p) :
    (P.quantitySheaf valid atlas atlas_valid).IsCoherent := by
  classical
  let hD := fun T => atlas.carriers_locallySplit P atlas_valid valid.1 T
  let A := fun (T : CoGrothendieck F) j => originalQuantityTypeSheaf B (P.quantities.type j) T (hD T)
  let τ : {T T' : CoGrothendieck F} → (f : T' ⟶ T) → (j : P.quantities.Quantity) →
      (Scheme.Modules.pullback f.base).obj (A T j) ⟶ A T' j := fun f j =>
    (B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1 f _ _ (P.quantities.type j)).hom
  constructor
  · intro T
    have h : ∀ j, τ (𝟙 T) j = (Scheme.Modules.pullbackId T.base).hom.app (A T j) := fun j =>
      quantityTypePullback_identity_of_generators B valid.1 valid.2.1 valid.2.2.2.2.1
        T (hD T) (P.quantities.type j) (hid T (hD T) (P.quantities.type j).generators)
    change inv (sigmaComparison (Scheme.Modules.pullback (𝟙 T.base)) (A T)) ≫
      Limits.Sigma.map (τ (𝟙 T)) = (Scheme.Modules.pullbackId T.base).hom.app (∐ A T)
    rw [show τ (𝟙 T) = fun j => (Scheme.Modules.pullbackId T.base).hom.app (A T j) from funext h]
    exact coproductTransition_id (Scheme.Modules.pullback (𝟙 T.base))
      (Scheme.Modules.pullbackId T.base) (A T)
  · intro T₀ T₁ T₂ f g
    have h : ∀ j, τ (f ≫ g) j =
        (Scheme.Modules.pullbackComp f.base g.base).inv.app (A T₂ j) ≫
          (Scheme.Modules.pullback f.base).map (τ g j) ≫ τ f j := fun j =>
      quantityTypePullback_composition_of_generators B valid.1 valid.2.1 valid.2.2.2.2.1
        f g (hD T₀) (hD T₁) (hD T₂) (P.quantities.type j)
        (hcomp f g (hD T₀) (hD T₁) (hD T₂) (P.quantities.type j).generators)
    change inv (sigmaComparison (Scheme.Modules.pullback (f.base ≫ g.base)) (A T₂)) ≫
        Limits.Sigma.map (τ (f ≫ g)) =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (∐ A T₂) ≫
        (Scheme.Modules.pullback f.base).map
          (inv (sigmaComparison (Scheme.Modules.pullback g.base) (A T₂)) ≫ Limits.Sigma.map (τ g)) ≫
            inv (sigmaComparison (Scheme.Modules.pullback f.base) (A T₁)) ≫ Limits.Sigma.map (τ f)
    exact coproductTransition_comp (Scheme.Modules.pullback g.base) (Scheme.Modules.pullback f.base)
      (Scheme.Modules.pullback (f.base ≫ g.base)) (Scheme.Modules.pullbackComp f.base g.base)
      (A T₂) (A T₁) (A T₀) (τ g) (τ f) (τ (f ≫ g)) h


/-- A factorization of `s` and a naturality square between the middle
isomorphisms combine to replace two mapped steps by the image of their
composite. The initial comparison `c` and final comparison `d'` remain in
the same order. -/
private theorem isoTransition_comp_of_constraints {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {A B D : C} {K X Y Z : E}
    (c : K ≅ F.obj A) (a : A ≅ B) (b : B ≅ D)
    (a' : F.obj B ≅ X) (b' : X ≅ Y) (c' : F.obj D ≅ Y) (d' : Y ≅ Z)
    (s : K ≅ X) (hs : s = c ≪≫ F.mapIso a ≪≫ a')
    (hn : F.mapIso b ≪≫ c' = a' ≪≫ b') :
    s ≪≫ b' ≪≫ d' = c ≪≫ F.mapIso (a ≪≫ b) ≪≫ c' ≪≫ d' := by
  rw [hs, CategoryTheory.Functor.mapIso_trans]
  simpa only [Iso.trans_assoc] using
    congrArg (fun e => c ≪≫ F.mapIso a ≪≫ e ≪≫ d') hn.symm


/-- Free-module transport for two successive set-carrier isomorphisms
agrees with transport along their composite. The direct route begins
with pullback along `f ≫ g`; the successive route begins with the inverse
module pullback composition constraint, then uses the `g` and `f`
comparisons and their respective carrier transports. -/
private theorem freeComparison_comp {T U V : Scheme.{u}} (f : V ⟶ U) (g : U ⟶ T)
    (D₂ : FppfSetCarrier T) (D₁ : FppfSetCarrier U) (D₀ : FppfSetCarrier V)
    (h₂ : D₂.IsLocallySplit) (h₁ : D₁.IsLocallySplit) (h₀ : D₀.IsLocallySplit)
    (e₂ : (fppfTopology.overMapPullback (Type u) g).obj D₂ ≅ D₁)
    (e₁ : (fppfTopology.overMapPullback (Type u) f).obj D₁ ≅ D₀) :
    freeFppfSetModulePullbackIso D₂ h₂ (f ≫ g) ≪≫
      freeFppfSetModuleIso ((fppfTopology.overMapPullback (Type u) (f ≫ g)).obj D₂) D₀
        (h₂.pullback (f ≫ g)) h₀
        (((fppfTopology.overMapPullbackComp (Type u) f g).app D₂).symm ≪≫
          (fppfTopology.overMapPullback (Type u) f).mapIso e₂ ≪≫ e₁) =
      ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D₂ h₂)).symm ≪≫
        (Scheme.Modules.pullback f).mapIso
          (freeFppfSetModulePullbackIso D₂ h₂ g ≪≫
            freeFppfSetModuleIso ((fppfTopology.overMapPullback (Type u) g).obj D₂) D₁
              (h₂.pullback g) h₁ e₂) ≪≫
          (freeFppfSetModulePullbackIso D₁ h₁ f ≪≫
            freeFppfSetModuleIso ((fppfTopology.overMapPullback (Type u) f).obj D₁) D₀
              (h₁.pullback f) h₀ e₁) := by
  let Dfg := (fppfTopology.overMapPullback (Type u) (f ≫ g)).obj D₂
  let Dg := (fppfTopology.overMapPullback (Type u) g).obj D₂
  let Dgf := (fppfTopology.overMapPullback (Type u) f).obj Dg
  let Df₁ := (fppfTopology.overMapPullback (Type u) f).obj D₁
  let e := ((fppfTopology.overMapPullbackComp (Type u) f g).app D₂).symm
  let a := freeFppfSetModulePullbackIso D₂ h₂ g
  let b := freeFppfSetModuleIso Dg D₁ (h₂.pullback g) h₁ e₂
  let a' := freeFppfSetModulePullbackIso Dg (h₂.pullback g) f
  let b' := freeFppfSetModuleIso Dgf Df₁ ((h₂.pullback g).pullback f) (h₁.pullback f)
    ((fppfTopology.overMapPullback (Type u) f).mapIso e₂)
  let c' := freeFppfSetModulePullbackIso D₁ h₁ f
  let d' := freeFppfSetModuleIso Df₁ D₀ (h₁.pullback f) h₀ e₁
  let s := freeFppfSetModulePullbackIso D₂ h₂ (f ≫ g) ≪≫
    freeFppfSetModuleIso Dfg Dgf (h₂.pullback (f ≫ g)) ((h₂.pullback g).pullback f) e
  have hS : s = ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D₂ h₂)).symm ≪≫
      (Scheme.Modules.pullback f).mapIso a ≪≫ a' := freeFppfSetModulePullbackIso_comp_inv D₂ h₂ f g
  have hN : (Scheme.Modules.pullback f).mapIso b ≪≫ c' = a' ≪≫ b' :=
    freeFppfSetModuleIso_pullback Dg D₁ (h₂.pullback g) h₁ e₂ f
  have hMap := freeIso_comp_three Dfg Dgf Df₁ D₀ (h₂.pullback (f ≫ g))
    ((h₂.pullback g).pullback f) (h₁.pullback f) h₀ e
    ((fppfTopology.overMapPullback (Type u) f).mapIso e₂) e₁
  calc
    _ = s ≪≫ b' ≪≫ d' := by
      rw [hMap]
      simp only [s, b', d', Iso.trans_assoc]
    _ = _ := isoTransition_comp_of_constraints (Scheme.Modules.pullback f)
      ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D₂ h₂)).symm
      a b a' b' c' d' s hS hN


/-- The syntax-induced original input comparison preserves identity. -/
theorem PrimitiveStructureOnStack.typeTransition_id (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (coherent : B.SetTransitionsCoherent)
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    B.typeTransition admissible (𝟙 T) hD hD p =
      (Scheme.Modules.pullbackId T.base).hom.app
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p) := by
  apply typeTransition_identity_of_free B admissible T hD
  intro j
  change (freeFppfSetModulePullbackIso (B.setCarrier T j) (hD j) (𝟙 T.base)).hom ≫
    (freeFppfSetModuleIso _ _ ((hD j).pullback (𝟙 T.base)) (hD j)
      (B.setTransitionIso admissible (𝟙 T) j)).hom = _
  rw [B.setTransitionIso_id admissible coherent T j]
  exact congrArg Iso.hom (freeFppfSetModulePullbackIso_id (B.setCarrier T j) (hD j))

/-- On a quantity type presented by generators and relations, the
forward pullback comparison along an identity is the canonical module
pullback identity. Input identity coherence descends through the
cokernel projection of the written differential. -/
theorem PrimitiveStructureOnStack.quantityTypePullback_id (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) (coherent : B.SetTransitionsCoherent)
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    (B.quantityTypePullbackIso admissible preserves compatible (𝟙 T) hD hD p).hom =
      (Scheme.Modules.pullbackId T.base).hom.app (originalQuantityTypeSheaf B p T hD) :=
  quantityTypePullback_identity_of_generators B admissible preserves compatible T hD p
    (B.typeTransition_id admissible coherent T hD p.generators)

/-- Restricting a unit-valued quantity map along an identity returns
the same map: the inverse quantity comparison and the unit comparison
are the canonical identity constraints, so naturality cancels them. -/
theorem PrimitiveStructureOnStack.quantityTypeRestrict_id (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) (coherent : B.SetTransitionsCoherent)
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (q : originalQuantityTypeSheaf B p T hD ⟶ unitModule T.base) :
    B.quantityTypeRestrict admissible preserves compatible (𝟙 T) hD hD p q = q :=
  moduleHomPullback_id q
    (B.quantityTypePullbackIso admissible preserves compatible (𝟙 T) hD hD p)
    (RealizationFamilies.unitModulePullbackIso (𝟙 T.base))
    (B.quantityTypePullback_id admissible preserves compatible coherent T hD p)
    (RealizationFamilies.unitModulePullbackIso_id T.base)


/-- The original input comparison preserves composition, including the
original slice-site set comparison and both original structural arrows. -/
theorem PrimitiveStructureOnStack.typeTransition_comp (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (coherent : B.SetTransitionsCoherent)
    {T₀ T₁ T₂ : CoGrothendieck F} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (hD₀ : ∀ j, (B.setCarrier T₀ j).IsLocallySplit)
    (hD₁ : ∀ j, (B.setCarrier T₁ j).IsLocallySplit)
    (hD₂ : ∀ j, (B.setCarrier T₂ j).IsLocallySplit)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    B.typeTransition admissible (f ≫ g) hD₂ hD₀ p =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app
          (linearTypeSheaf (fun s => (B.moduleCarrier s).module T₂) (B.setCarrier T₂) hD₂ p) ≫
        (Scheme.Modules.pullback f.base).map (B.typeTransition admissible g hD₂ hD₁ p) ≫
          B.typeTransition admissible f hD₁ hD₀ p := by
  apply typeTransition_composition_of_free B admissible f g hD₀ hD₁ hD₂
  intro j
  change (freeFppfSetModulePullbackIso (B.setCarrier T₂ j) (hD₂ j) (f.base ≫ g.base) ≪≫
    freeFppfSetModuleIso _ _ ((hD₂ j).pullback (f.base ≫ g.base)) (hD₀ j)
      (B.setTransitionIso admissible (f ≫ g) j)).hom =
        (((Scheme.Modules.pullbackComp f.base g.base).app
            (freeFppfSetModule (B.setCarrier T₂ j) (hD₂ j))).symm ≪≫
          (Scheme.Modules.pullback f.base).mapIso
            (freeFppfSetModulePullbackIso (B.setCarrier T₂ j) (hD₂ j) g.base ≪≫
              freeFppfSetModuleIso _ _ ((hD₂ j).pullback g.base) (hD₁ j)
                (B.setTransitionIso admissible g j)) ≪≫
            (freeFppfSetModulePullbackIso (B.setCarrier T₁ j) (hD₁ j) f.base ≪≫
              freeFppfSetModuleIso _ _ ((hD₁ j).pullback f.base) (hD₀ j)
                (B.setTransitionIso admissible f j))).hom
  rw [B.setTransitionIso_comp admissible coherent f g j]
  exact congrArg Iso.hom (freeComparison_comp f.base g.base
    (B.setCarrier T₂ j) (B.setCarrier T₁ j) (B.setCarrier T₀ j) (hD₂ j) (hD₁ j) (hD₀ j)
    (B.setTransitionIso admissible g j) (B.setTransitionIso admissible f j))

/-- The forward comparison for a quantity type along `f ≫ g` factors
through the inverse module pullback composition constraint, the pullback
along `f` of the `g` comparison, and the `f` comparison. This is induced
by the same factorization on its generator sheaf. -/
theorem PrimitiveStructureOnStack.quantityTypePullback_comp (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) (coherent : B.SetTransitionsCoherent)
    {T₀ T₁ T₂ : CoGrothendieck F} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (hD₀ : ∀ j, (B.setCarrier T₀ j).IsLocallySplit)
    (hD₁ : ∀ j, (B.setCarrier T₁ j).IsLocallySplit)
    (hD₂ : ∀ j, (B.setCarrier T₂ j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    (B.quantityTypePullbackIso admissible preserves compatible (f ≫ g) hD₂ hD₀ p).hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (originalQuantityTypeSheaf B p T₂ hD₂) ≫
        (Scheme.Modules.pullback f.base).map
          (B.quantityTypePullbackIso admissible preserves compatible g hD₂ hD₁ p).hom ≫
            (B.quantityTypePullbackIso admissible preserves compatible f hD₁ hD₀ p).hom :=
  quantityTypePullback_composition_of_generators B admissible preserves compatible
    f g hD₀ hD₁ hD₂ p (B.typeTransition_comp admissible coherent f g hD₀ hD₁ hD₂ p.generators)

/-- A unit-valued quantity map restricted along `f ≫ g` is the map
obtained by restricting first along `g` and then along `f`. Coherence of
the quantity source comparisons and the unit target comparisons gives
the equality after conjugating the pulled-back hom. -/
theorem PrimitiveStructureOnStack.quantityTypeRestrict_comp (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) (coherent : B.SetTransitionsCoherent)
    {T₀ T₁ T₂ : CoGrothendieck F} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (hD₀ : ∀ j, (B.setCarrier T₀ j).IsLocallySplit)
    (hD₁ : ∀ j, (B.setCarrier T₁ j).IsLocallySplit)
    (hD₂ : ∀ j, (B.setCarrier T₂ j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (q : originalQuantityTypeSheaf B p T₂ hD₂ ⟶ unitModule T₂.base) :
    B.quantityTypeRestrict admissible preserves compatible (f ≫ g) hD₂ hD₀ p q =
      B.quantityTypeRestrict admissible preserves compatible f hD₁ hD₀ p
        (B.quantityTypeRestrict admissible preserves compatible g hD₂ hD₁ p q) :=
  moduleHomPullback_comp f.base g.base q
    (B.quantityTypePullbackIso admissible preserves compatible g hD₂ hD₁ p)
    (B.quantityTypePullbackIso admissible preserves compatible f hD₁ hD₀ p)
    (B.quantityTypePullbackIso admissible preserves compatible (f ≫ g) hD₂ hD₀ p)
    (RealizationFamilies.unitModulePullbackIso g.base)
    (RealizationFamilies.unitModulePullbackIso f.base)
    (RealizationFamilies.unitModulePullbackIso (f.base ≫ g.base))
    (B.quantityTypePullback_comp admissible preserves compatible coherent f g hD₀ hD₁ hD₂ p)
    (RealizationFamilies.unitModulePullbackIso_comp g.base f.base)

/-- The actual quantity module family satisfies identity and composition
using the original primitive comparisons, without an extra coherence input. -/
theorem StackQuantityProblem.quantitySheaf_isCoherent {B : PrimitiveStructureOnStack F k}
    (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid) :
    (P.quantitySheaf valid atlas atlas_valid).IsCoherent :=
  quantitySheaf_coherent_of_input P valid atlas atlas_valid
    (fun T hD p => B.typeTransition_id valid.1 valid.2.2.2.1 T hD p)
    (fun f g hD₀ hD₁ hD₂ p => B.typeTransition_comp valid.1 valid.2.2.2.1 f g hD₀ hD₁ hD₂ p)

end SHIGURE.StackQuantities
