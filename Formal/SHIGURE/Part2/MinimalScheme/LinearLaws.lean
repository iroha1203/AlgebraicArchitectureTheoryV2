import Formal.SHIGURE.Part2.MinimalScheme.Minimality
import Formal.SHIGURE.Part2.MinimalRing.Systems
import Formal.SHIGURE.Part2.Families.SchemeLaws
import Formal.SHIGURE.Part2.Families.SchemeLawLocality

/-! # Written linear Laws on actual module sheaves

Typed finite syntax is evaluated both on actual sections and on actual sheaf
maps. The section comparison identifies the written Laws with equalities of
sheaf morphisms. Coefficients always come from the test scheme's base map.
-/

namespace SHIGURE.MinimalScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules SHIGURE.Minimal SHIGURE.SchemeDescent
noncomputable section
universe u
variable {S : Type u} {Op : S → S → Type u}
variable {X Y : Scheme.{u}} {p q : S → ℕ}

/-- The endpoints of a linear expression distinguish states from the fixed input and output spaces. -/
inductive LinearPort (S : Type u)
  | state : S → LinearPort S
  | input : S → LinearPort S
  | output : S → LinearPort S

/-- Written linear expressions are typed finite syntax in the primitive maps. -/
inductive LinearExpression (k : Type u) (Op : S → S → Type u) :
    LinearPort S → LinearPort S → Type u
  | zero {a b} : LinearExpression k Op a b
  | id (a) : LinearExpression k Op a a
  | input (s) : LinearExpression k Op (.input s) (.state s)
  | operation {s t} (e : Op s t) : LinearExpression k Op (.state s) (.state t)
  | observe (s) : LinearExpression k Op (.state s) (.output s)
  | add {a b} : LinearExpression k Op a b → LinearExpression k Op a b → LinearExpression k Op a b
  | smul {a b} : k → LinearExpression k Op a b → LinearExpression k Op a b
  | comp {a b c} : LinearExpression k Op a b → LinearExpression k Op b c → LinearExpression k Op a c

/-- A written Law is an equality of two expressions with identical typed endpoints. -/
structure LinearLaw (k : Type u) (Op : S → S → Type u) where
  source : LinearPort S
  target : LinearPort S
  left : LinearExpression k Op source target
  right : LinearExpression k Op source target

/-- Small Law families retain every written equation, without a finiteness assumption. -/
structure LinearLawPresentation (k : Type u) (Op : S → S → Type u) where
  Index : Type u
  law : Index → LinearLaw k Op

variable {k R : Type u} [CommRing k] [CommRing R]

/-- The actual coefficient module at a typed input, state, or output port. -/
def moduleAtPort (E : S → ModuleCat.{u} R) (p q : S → ℕ) : LinearPort S → ModuleCat.{u} R
  | .state s => E s
  | .input s => ModuleCat.of R (Fin (p s) → R)
  | .output s => ModuleCat.of R (Fin (q s) → R)

/-- Evaluate the written syntax by actual linear maps, finite sums, coefficients, and composition. -/
def evaluateLinearExpression (E : S → ModuleCat.{u} R)
    (A : MinimalRing.LinearSystem (R := R) Op (fun s => E s) (fun s => Fin (p s) → R))
    (observe : ∀ s, E s →ₗ[R] (Fin (q s) → R)) (c : k →+* R) :
    {a b : LinearPort S} → LinearExpression k Op a b →
      (moduleAtPort E p q a ⟶ moduleAtPort E p q b)
  | _, _, .zero => 0
  | _, _, .id _ => 𝟙 _
  | _, _, .input s => ModuleCat.ofHom (A.input s)
  | _, _, .operation e => ModuleCat.ofHom (A.operation e)
  | _, _, .observe s => ModuleCat.ofHom (observe s)
  | _, _, .add f g => evaluateLinearExpression E A observe c f + evaluateLinearExpression E A observe c g
  | _, _, .smul a f => ModuleCat.ofHom (c a • (evaluateLinearExpression E A observe c f).hom)
  | _, _, .comp f g => evaluateLinearExpression E A observe c f ≫ evaluateLinearExpression E A observe c g

/-- Actual sections of the fixed finite free sheaf have its specified standard coordinates. -/
def freeModuleSectionsEquiv (X : Scheme.{u}) (U : X.Opens) (n : ℕ) :
    (freeModule X n).val.obj (op U) ≃ₗ[Γ(X, U)] (Fin n → Γ(X, U)) :=
  freeModuleSectionsEquivOnOpen X U n

/-- A sheaf system gives the actual ring system of sections on every open. -/
def sectionsSystem (A : LinearSystem X Op p q) (U : X.Opens) :
    MinimalRing.LinearSystem (R := Γ(X, U)) Op
      (fun s => (A.carrier s).val.obj (op U)) (fun s => Fin (p s) → Γ(X, U)) where
  input s := ((A.input s).val.app (op U)).hom.comp (freeModuleSectionsEquiv X U (p s)).symm.toLinearMap
  operation e := ((A.operation e).val.app (op U)).hom

/-- The output maps of the actual ring system of sections use the same fixed output coordinates. -/
def sectionsObservation (A : LinearSystem X Op p q) (U : X.Opens) (s : S) :
    (A.carrier s).val.obj (op U) →ₗ[Γ(X, U)] (Fin (q s) → Γ(X, U)) :=
  (freeModuleSectionsEquiv X U (q s)).toLinearMap.comp ((A.observe s).val.app (op U)).hom

/-- The actual module sheaf at a typed input, carrier, or output port. -/
def sheafAtPort (A : LinearSystem X Op p q) : LinearPort S → X.Modules
  | .state s => A.carrier s
  | .input s => freeModule X (p s)
  | .output s => freeModule X (q s)

/-- The base coefficient map acts by its actual local scalar on every section. -/
def coefficientScalarMap (b : X ⟶ Spec (CommRingCat.of k)) (r : k) (M : X.Modules) : M ⟶ M where
  val := {
    app := fun U => ModuleCat.ofHom {
      toFun := fun m => RealizationFamilies.sectionBaseMap b U.unop r • m
      map_add' := fun m n => smul_add _ m n
      map_smul' := by
        intro a m
        change (RealizationFamilies.sectionBaseMap b U.unop r : Γ(X, U.unop)) •
            ((show Γ(X, U.unop) from a) • m) =
          (show Γ(X, U.unop) from a) • (RealizationFamilies.sectionBaseMap b U.unop r • m)
        exact smul_comm _ _ _ }
    naturality := by
      intro U V i
      ext m
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.restrictScalars.map_apply]
      change RealizationFamilies.sectionBaseMap b V.unop r • (M.val.map i).hom m =
        (M.val.map i).hom (RealizationFamilies.sectionBaseMap b U.unop r • m)
      rw [M.val.map_smul]
      have coefficient := RingHom.congr_fun
        (RealizationFamilies.sectionBaseMap_restrict b (leOfHom i.unop)) r
      exact congrArg (fun a => a • M.val.map i m) coefficient.symm }

/-- Actual module-sheaf morphisms commute with each base coefficient action. -/
@[reassoc] theorem coefficientScalarMap_naturality
    (b : X ⟶ Spec (CommRingCat.of k)) (r : k) {M N : X.Modules} (g : M ⟶ N) :
    coefficientScalarMap b r M ≫ g = g ≫ coefficientScalarMap b r N := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  exact (g.val.app (op U)).hom.map_smul (RealizationFamilies.sectionBaseMap b U r) m

/-- Every scheme pullback carries the base scalar action to the composite base scalar action. -/
theorem coefficientScalarMap_pullback (f : Y ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of k)) (r : k) (M : X.Modules) :
    (Scheme.Modules.pullback f).map (coefficientScalarMap b r M) =
      coefficientScalarMap (f ≫ b) r ((Scheme.Modules.pullback f).obj M) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have commute : coefficientScalarMap b r M ≫ adj.unit.app M =
      adj.unit.app M ≫ (Scheme.Modules.pushforward f).map
        (coefficientScalarMap (f ≫ b) r ((Scheme.Modules.pullback f).obj M)) := by
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    change ((adj.unit.app M).val.app (op U)).hom
        (RealizationFamilies.sectionBaseMap b U r • m) =
      RealizationFamilies.sectionBaseMap (f ≫ b) (f ⁻¹ᵁ U) r •
        (show ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ U)) from
          ((adj.unit.app M).val.app (op U)).hom m)
    rw [((adj.unit.app M).val.app (op U)).hom.map_smul]
    change f.app U (RealizationFamilies.sectionBaseMap b U r) •
        (show ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ U)) from
          ((adj.unit.app M).val.app (op U)).hom m) = _
    have coefficient := RingHom.congr_fun
      (RealizationFamilies.sectionBaseMap_appLE f b (U := U) (V := f ⁻¹ᵁ U) le_rfl) r
    simp only [Scheme.Hom.appLE_eq_app, RingHom.comp_apply] at coefficient
    exact congrArg (fun a : Γ(Y, f ⁻¹ᵁ U) =>
      a • (show ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ U)) from
        ((adj.unit.app M).val.app (op U)).hom m)) coefficient
  apply (adj.homEquiv M ((Scheme.Modules.pullback f).obj M)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact (adj.unit.naturality (coefficientScalarMap b r M)).symm.trans commute

/-- Written linear syntax also evaluates as an actual module-sheaf morphism. -/
def evaluateSheafLinearExpression (b : X ⟶ Spec (CommRingCat.of k)) (A : LinearSystem X Op p q) :
    {a c : LinearPort S} → LinearExpression k Op a c → (sheafAtPort A a ⟶ sheafAtPort A c)
  | _, _, .zero => 0
  | _, _, .id _ => 𝟙 _
  | _, _, .input s => A.input s
  | _, _, .operation e => A.operation e
  | _, _, .observe s => A.observe s
  | _, _, .add f g => evaluateSheafLinearExpression b A f + evaluateSheafLinearExpression b A g
  | a, _, .smul r f => coefficientScalarMap b r (sheafAtPort A a) ≫ evaluateSheafLinearExpression b A f
  | _, _, .comp f g => evaluateSheafLinearExpression b A f ≫ evaluateSheafLinearExpression b A g

/-- Actual port sections have precisely the fixed coordinates used by the written syntax. -/
def sheafAtPortSectionsEquiv (A : LinearSystem X Op p q) (U : X.Opens) :
    ∀ a : LinearPort S, (sheafAtPort A a).val.obj (op U) ≃ₗ[Γ(X, U)]
      moduleAtPort (R := Γ(X, U)) (fun s => (A.carrier s).val.obj (op U)) p q a
  | .state _ => LinearEquiv.refl _ _
  | .input s => freeModuleSectionsEquiv X U (p s)
  | .output s => freeModuleSectionsEquiv X U (q s)

/-- Actual port sheaves commute with pullback through the fixed free-coordinate comparisons. -/
def sheafAtPortPullbackIso (f : Y ⟶ X) (A : LinearSystem X Op p q) :
    ∀ a : LinearPort S, (Scheme.Modules.pullback f).obj (sheafAtPort A a) ≅
      sheafAtPort (pullbackSystem f A) a
  | .state _ => Iso.refl _
  | .input s => freeModulePullbackIso f (p s)
  | .output s => freeModulePullbackIso f (q s)

/-- Written linear syntax is compatible with actual arbitrary scheme pullback. -/
theorem evaluateSheafLinearExpression_pullback (f : Y ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of k)) (A : LinearSystem X Op p q)
    {a c : LinearPort S} (e : LinearExpression k Op a c) :
    (Scheme.Modules.pullback f).map (evaluateSheafLinearExpression b A e) ≫
      (sheafAtPortPullbackIso f A c).hom =
    (sheafAtPortPullbackIso f A a).hom ≫
      evaluateSheafLinearExpression (f ≫ b) (pullbackSystem f A) e := by
  induction e with
  | zero => simp only [evaluateSheafLinearExpression, Functor.map_zero, zero_comp, comp_zero]
  | id a =>
    change (Scheme.Modules.pullback f).map (𝟙 (sheafAtPort A a)) ≫
      (sheafAtPortPullbackIso f A a).hom = (sheafAtPortPullbackIso f A a).hom ≫ 𝟙 _
    rw [(Scheme.Modules.pullback f).map_id, Category.id_comp, Category.comp_id]
  | input s =>
    change (Scheme.Modules.pullback f).map (A.input s) ≫ 𝟙 _ =
      (freeModulePullbackIso f (p s)).hom ≫
        ((freeModulePullbackIso f (p s)).inv ≫ (Scheme.Modules.pullback f).map (A.input s))
    simp only [Category.comp_id, Iso.hom_inv_id_assoc]
  | operation e =>
    change (Scheme.Modules.pullback f).map (A.operation e) ≫ 𝟙 _ =
      𝟙 _ ≫ (Scheme.Modules.pullback f).map (A.operation e)
    rw [Category.comp_id, Category.id_comp]
  | observe s =>
    change (Scheme.Modules.pullback f).map (A.observe s) ≫ (freeModulePullbackIso f (q s)).hom =
      𝟙 _ ≫ ((Scheme.Modules.pullback f).map (A.observe s) ≫ (freeModulePullbackIso f (q s)).hom)
    rw [Category.id_comp]
  | add e g ihe ihg =>
    simp only [evaluateSheafLinearExpression, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add, ihe, ihg]
  | smul r e ihe =>
    simp only [evaluateSheafLinearExpression, Functor.map_comp, Category.assoc]
    rw [ihe, ← Category.assoc, coefficientScalarMap_pullback,
      coefficientScalarMap_naturality, Category.assoc]
  | comp e g ihe ihg =>
    simp only [evaluateSheafLinearExpression, Functor.map_comp, Category.assoc]
    rw [ihg, ← Category.assoc, ihe, Category.assoc]

/-- The sheaf interpretation agrees with the specified actual section interpretation. -/
theorem evaluateSheafLinearExpression_sections (b : X ⟶ Spec (CommRingCat.of k))
    (A : LinearSystem X Op p q) (U : X.Opens) {a c : LinearPort S}
    (e : LinearExpression k Op a c) :
    ∀ m : (sheafAtPort A a).val.obj (op U),
      sheafAtPortSectionsEquiv A U c ((evaluateSheafLinearExpression b A e).val.app (op U) m) =
        (evaluateLinearExpression (R := Γ(X, U)) (fun s => (A.carrier s).val.obj (op U))
          (sectionsSystem A U) (sectionsObservation A U)
          (RealizationFamilies.sectionBaseMap b U) e).hom (sheafAtPortSectionsEquiv A U a m) := by
  induction e with
  | zero =>
    intro m
    exact (sheafAtPortSectionsEquiv A U _).map_zero
  | id a => intro m; rfl
  | input s =>
    intro m
    change ((A.input s).val.app (op U)).hom m =
      ((A.input s).val.app (op U)).hom
        ((freeModuleSectionsEquiv X U (p s)).symm (freeModuleSectionsEquiv X U (p s) m))
    rw [LinearEquiv.symm_apply_apply]
  | operation e => intro m; rfl
  | observe s => intro m; rfl
  | add e f ihe ihf =>
    intro m
    change sheafAtPortSectionsEquiv A U _
      ((evaluateSheafLinearExpression b A e).val.app (op U) m +
        (evaluateSheafLinearExpression b A f).val.app (op U) m) = _
    rw [map_add, ihe, ihf]
    rfl
  | smul r e ihe =>
    intro m
    change sheafAtPortSectionsEquiv A U _
      ((evaluateSheafLinearExpression b A e).val.app (op U)
        (RealizationFamilies.sectionBaseMap b U r • m)) = _
    rw [((evaluateSheafLinearExpression b A e).val.app (op U)).hom.map_smul,
      (sheafAtPortSectionsEquiv A U _).map_smul, ihe]
    rfl
  | comp e f ihe ihf =>
    intro m
    change sheafAtPortSectionsEquiv A U _
      ((evaluateSheafLinearExpression b A f).val.app (op U)
        ((evaluateSheafLinearExpression b A e).val.app (op U) m)) = _
    rw [ihf, ihe]
    rfl

/-- Written linear Laws are evaluated on actual affine sections and the actual base coefficient map. -/
def SatisfiesLinearLaws (P : LinearLawPresentation k Op)
    (b : X ⟶ Spec (CommRingCat.of k)) (A : LinearSystem X Op p q) : Prop :=
  ∀ U : X.affineOpens, ∀ i : P.Index,
    evaluateLinearExpression (R := Γ(X, U.1)) (fun s => (A.carrier s).val.obj (op U.1))
        (sectionsSystem A U.1) (sectionsObservation A U.1)
        (RealizationFamilies.sectionBaseMap b U.1) (P.law i).left =
      evaluateLinearExpression (R := Γ(X, U.1)) (fun s => (A.carrier s).val.obj (op U.1))
        (sectionsSystem A U.1) (sectionsObservation A U.1)
        (RealizationFamilies.sectionBaseMap b U.1) (P.law i).right

/-- Equality of actual module-sheaf maps is detected by their affine section maps. -/
private theorem moduleMap_eq_of_affineSections {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ U : X.affineOpens, f.val.app (op U.1) = g.val.app (op U.1)) : f = g := by
  apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext M.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj N)
    (show TopologicalSpace.Opens.IsBasis (Set.range (fun U : X.affineOpens => U.1)) by
      simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using X.isBasis_affineOpens)
  intro U
  ext m
  exact ConcreteCategory.congr_hom (h U) m

/-- The written affine-section Laws are precisely the equalities of their actual sheaf maps. -/
theorem satisfiesLinearLaws_iff_sheaf (P : LinearLawPresentation k Op)
    (b : X ⟶ Spec (CommRingCat.of k)) (A : LinearSystem X Op p q) :
    SatisfiesLinearLaws P b A ↔ ∀ i : P.Index,
      evaluateSheafLinearExpression b A (P.law i).left =
        evaluateSheafLinearExpression b A (P.law i).right := by
  constructor
  · intro h i
    apply moduleMap_eq_of_affineSections
    intro U
    ext m
    apply (sheafAtPortSectionsEquiv A U.1 (P.law i).target).injective
    rw [evaluateSheafLinearExpression_sections, evaluateSheafLinearExpression_sections, h U i]
  · intro h U i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    obtain ⟨v, rfl⟩ := (sheafAtPortSectionsEquiv A U.1 (P.law i).source).surjective m
    rw [← evaluateSheafLinearExpression_sections, ← evaluateSheafLinearExpression_sections, h i]

/-- Every scheme pullback preserves the actual written linear equations. -/
theorem SatisfiesLinearLaws.pullback {P : LinearLawPresentation k Op}
    {b : X ⟶ Spec (CommRingCat.of k)} {A : LinearSystem X Op p q}
    (h : SatisfiesLinearLaws P b A) (f : Y ⟶ X) :
    SatisfiesLinearLaws P (f ≫ b) (pullbackSystem f A) := by
  rw [satisfiesLinearLaws_iff_sheaf] at h ⊢
  intro i
  apply (cancel_epi (sheafAtPortPullbackIso f A (P.law i).source).hom).1
  rw [← evaluateSheafLinearExpression_pullback, ← evaluateSheafLinearExpression_pullback, h i]


end
end SHIGURE.MinimalScheme
