import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ModuleSheafNaturalMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricFreeNaturalMaps
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSections
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientAffineSections
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Affine coordinates and recovery on all test schemes

An independent natural family is detected by its values on affine test
schemes. The detection theorem uses the original module-valued points and
actual pullbacks; it does not replace an arbitrary test scheme with its
global ring. Free affine coordinates will use this detection to recover
all values from generic polynomial extraction.
-/

universe u v w
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TopologicalSpace

variable {X : Scheme.{u}}

/-- Actual module morphisms are detected after pullback to the affine open cover. -/
private theorem moduleHom_eq_of_affine_pullbacks {P Q : X.Modules} (a b : P ⟶ Q)
    (h : ∀ U : X.affineOpens,
      (Scheme.Modules.pullback U.property.fromSpec).map a =
        (Scheme.Modules.pullback U.property.fromSpec).map b) : a = b := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  have hb : Opens.IsBasis (Set.range (fun U : X.affineOpens => U.1)) := by
    simpa only [Subtype.range_coe_subtype] using X.isBasis_affineOpens
  apply TopCat.Sheaf.hom_ext P.presheaf ⟨Q.presheaf, Q.isSheaf⟩ hb
  intro U
  suffices hU : a.val.app (op U.1) = b.val.app (op U.1) by
    ext x
    exact congrArg (fun f => f x) hU
  apply (cancel_epi (affineModuleSectionsIso U.property P).hom).mp
  rw [← affineModuleSectionsIso_naturality, ← affineModuleSectionsIso_naturality]
  congr 1
  have hr : (Scheme.Modules.restrictFunctor U.property.fromSpec).map a =
      (Scheme.Modules.restrictFunctor U.property.fromSpec).map b := by
    apply (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).hom.app Q)).mp
    rw [(Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).hom.naturality a,
      (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).hom.naturality b, h U]
  exact congrArg (moduleSpecΓFunctor (R := Γ(X, U.1))).map hr

/-- Actual module-valued points on an arbitrary test scheme are determined
by their pullbacks to its affine charts. No projectivity or freeness of
global sections is assumed. -/
theorem modulePoint_eq_of_affine_pullbacks {T : Scheme.{u}} (g : T ⟶ X)
    (E : X.Modules) (a b : ModulePoint E g)
    (h : ∀ U : T.affineOpens,
      modulePointPullback g U.property.fromSpec E a =
        modulePointPullback g U.property.fromSpec E b) : a = b := by
  apply moduleHom_eq_of_affine_pullbacks
  intro U
  have hp := h U
  apply (cancel_epi (RealizationFamilies.unitModulePullbackIso U.property.fromSpec).inv).mp
  apply (cancel_mono ((Scheme.Modules.pullbackComp U.property.fromSpec g).hom.app E)).mp
  simpa only [modulePointPullback, Category.assoc] using hp

/-- Independent natural families agree on all schemes once they agree on
all affine test schemes. Naturality supplies the chart restrictions and
sheaf separation recovers the original nonaffine test value. -/
theorem SheafNaturalMap.ext_affine_tests {E F : X.Modules} {a b : SheafNaturalMap E F}
    (h : ∀ (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (x : ModulePoint E g),
      a.app T g x = b.app T g x) : a = b := by
  apply SheafNaturalMap.ext
  intro T g x
  apply modulePoint_eq_of_affine_pullbacks g F
  intro U
  rw [a.naturality, b.naturality]
  exact h (Spec Γ(T, U.1)) (U.property.fromSpec ≫ g)
    (modulePointPullback g U.property.fromSpec E x)

/-- Pull an actual point along a slice morphism, retaining its actual
base-map triangle through the canonical pullback equality comparison. -/
def modulePointPullbackOver {T T' : Scheme.{u}} {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (E : X.Modules) (x : ModulePoint E g) : ModulePoint E g' :=
  modulePointPullback g t.left E x ≫ (Scheme.Modules.pullbackCongr (Over.w t)).hom.app E

/-- Independent natural maps commute with actual slice test morphisms,
including the equality comparison for their base triangles. -/
theorem SheafNaturalMap.naturality_over {E F : X.Modules} (η : SheafNaturalMap E F)
    {T T' : Scheme.{u}} {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (x : ModulePoint E g) :
    modulePointPullbackOver t F (η.app T g x) =
      η.app T' g' (modulePointPullbackOver t E x) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change T' ⟶ T at f
  change f ≫ g = g' at hf
  subst g'
  simpa only [modulePointPullbackOver, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.comp_id] using η.naturality g f x

/-- Compatible sections of an actual module sheaf are exactly its section
on the top open; the inverse uses the original restriction maps. -/
def moduleSectionsTopEquiv (M : X.Modules) : M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun x := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op x)
    (fun {U V} i => by
      change M.val.map i (M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op x) =
        M.val.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op x
      rw [← M.val.map_comp_apply]
      exact congrArg (fun j : op (⊤ : X.Opens) ⟶ V => M.val.map j x)
        (Subsingleton.elim _ _))
  left_inv s := PresheafOfModules.sections_ext _ _ (fun U =>
    s.property (homOfLE (show U.unop ≤ ⊤ from le_top)).op)
  right_inv x := by
    change M.val.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_rfl)).op x = x
    have hi : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_rfl)).op = 𝟙 (op ⊤) :=
      Subsingleton.elim _ _
    rw [hi, M.val.map_id]
    rfl

/-- A genuine module-valued point is read as the actual top-open section
of the pulled-back sheaf, using the existing unit-Hom equivalence. -/
def modulePointTopEquiv (E : X.Modules) {T : Scheme.{u}} (g : T ⟶ X) :
    ModulePoint E g ≃ ((Scheme.Modules.pullback g).obj E).val.obj (op ⊤) :=
  ((Scheme.Modules.pullback g).obj E).unitHomEquiv.trans
    (moduleSectionsTopEquiv ((Scheme.Modules.pullback g).obj E))

/-- Reading a point evaluates its original structure-module morphism on one. -/
@[simp] theorem modulePointTopEquiv_apply (E : X.Modules) {T : Scheme.{u}} (g : T ⟶ X)
    (x : ModulePoint E g) :
    modulePointTopEquiv E g x = x.val.app (op ⊤) (1 : Γ(T, ⊤)) := by
  change (((Scheme.Modules.pullback g).obj E).unitHomEquiv x).val (op ⊤) = _
  exact SheafOfModules.unitHomEquiv_apply_coe _ x (op ⊤)

/-- The top section of a pulled-back actual point is the original
pullback adjunction unit, followed by the canonical composition constraint. -/
theorem modulePointPullback_top {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T)
    (E : X.Modules) (x : ModulePoint E g) :
    modulePointTopEquiv E (f ≫ g) (modulePointPullback g f E x) =
      ((Scheme.Modules.pullbackComp f g).hom.app E).val.app (op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback g).obj E)).val.app (op ⊤) (modulePointTopEquiv E g x)) := by
  simp only [modulePointTopEquiv_apply]
  change ((Scheme.Modules.pullbackComp f g).hom.app E).val.app (op ⊤)
      (((RealizationFamilies.unitModulePullbackIso f).inv ≫
        (Scheme.Modules.pullback f).map x).val.app (op ⊤) (1 : T'.presheaf.obj (op ⊤))) = _
  rw [unitPointPullback_top]

/-- The actual affine section maps respect composition with the canonical pullback comparison. -/
private theorem affineSectionsMap_comp {Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (M : X.Modules) (U : X.affineOpens) (V : Y.affineOpens) (W : Z.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) (inside' : W.1 ≤ g ⁻¹ᵁ V.1)
    (x : M.val.obj (op U.1)) :
    ((Scheme.Modules.pullbackComp g f).hom.app M).val.app (op W.1)
      (affinePullbackSectionsMap g ((Scheme.Modules.pullback f).obj M) V W inside'
        (affinePullbackSectionsMap f M U V inside x)) =
      affinePullbackSectionsMap (g ≫ f) M U W
        (inside'.trans (g.preimage_mono inside)) x := by
  let P := (Scheme.Modules.pullback f).obj M
  let Q := (Scheme.Modules.pullback g).obj P
  let c := Scheme.Modules.pullbackComp g f
  have h := congrArg (fun m => m.val.app (op U.1) x) (pullbackComp_inv_unit f g M)
  change (c.inv.app M).val.app (op ((g ≫ f) ⁻¹ᵁ U.1))
      (((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).unit.app M).val.app (op U.1) x) =
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.app (op (f ⁻¹ᵁ U.1)))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) x) at h
  have natural := congrArg (fun m => m
    (((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).unit.app M).val.app (op U.1) x))
    ((c.inv.app M).val.naturality
      (homOfLE (inside'.trans (g.preimage_mono inside))).op)
  change (c.inv.app M).val.app (op W.1)
      (((Scheme.Modules.pullback (g ≫ f)).obj M).presheaf.map _ _) =
    Q.presheaf.map _ ((c.inv.app M).val.app (op ((g ≫ f) ⁻¹ᵁ U.1)) _) at natural
  have normalized : (c.inv.app M).val.app (op W.1)
      (affinePullbackSectionsMap (g ≫ f) M U W
        (inside'.trans (g.preimage_mono inside)) x) =
      affinePullbackSectionsMap g P V W inside' (affinePullbackSectionsMap f M U V inside x) := by
    rw [affinePullbackSectionsMap_apply]
    apply natural.trans
    rw [h]
    have un := congrArg (fun m => m
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) x))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.naturality
        (homOfLE inside).op)
    change (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.app (op V.1))
        (P.presheaf.map (homOfLE inside).op _) =
      Q.presheaf.map (homOfLE (g.preimage_mono inside)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.app (op (f ⁻¹ᵁ U.1)) _) at un
    simp only [affinePullbackSectionsMap_apply]
    have mapped := congrArg (fun y => Q.presheaf.map (homOfLE inside').op y) un
    have restrictions : Q.presheaf.map (homOfLE
        (inside'.trans (g.preimage_mono inside))).op =
        Q.presheaf.map (homOfLE (g.preimage_mono inside)).op ≫
          Q.presheaf.map (homOfLE inside').op := by
      rw [← CategoryTheory.Functor.map_comp]
      exact congrArg Q.presheaf.map (Subsingleton.elim _ _)
    have same := congrArg (fun k => k
      ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.app
        (op (f ⁻¹ᵁ U.1)))
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) x)))
      restrictions
    exact same.trans mapped.symm
  rw [← normalized]
  exact congrArg (fun m => m.val.app (op W.1)
    (affinePullbackSectionsMap (g ≫ f) M U W
      (inside'.trans (g.preimage_mono inside)) x)) (c.app M).inv_hom_id

/-- Equal base morphisms give the same actual affine section map after the canonical comparison. -/
private theorem affineSectionsMap_congr {Y : Scheme.{u}} {f g : Y ⟶ X}
    (same : f = g) (M : X.Modules) (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) (inside' : V.1 ≤ g ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    ((Scheme.Modules.pullbackCongr same).hom.app M).val.app (op V.1)
      (affinePullbackSectionsMap f M U V inside x) =
      affinePullbackSectionsMap g M U V inside' x := by
  subst g
  rfl

-- These private computation maps isolate the native section modules.
-- Keeping their bodies opaque prevents repeated expansion of sheaf pullback instances.
/-- The original pullback unit on top sections, bundled semilinearly and kept opaque for reuse. -/
@[irreducible] private def pullbackUnitTopMap {T T' : Scheme.{u}} (f : T' ⟶ T) (M : T.Modules) :
    M.val.obj (op ⊤) →ₛₗ[f.appTop.hom] ((Scheme.Modules.pullback f).obj M).val.obj (op ⊤) where
  toFun v := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) v
  map_add' x y :=
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤)).hom.map_add x y
  map_smul' r v :=
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤)).hom.map_smul r v

/-- The opaque semilinear map evaluates as the actual pullback adjunction unit. -/
private theorem pullbackUnitTopMap_apply {T T' : Scheme.{u}} (f : T' ⟶ T) (M : T.Modules)
    (v : M.val.obj (op ⊤)) : pullbackUnitTopMap f M v =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) v := by
  unfold pullbackUnitTopMap
  rfl

/-- The semilinear top-section map retains the original pullback composition and base-equality comparisons. -/
@[irreducible] private def modulePointPullbackTopMap {T T' : Scheme.{u}}
    {g : T ⟶ X} {g' : T' ⟶ X} (f : T' ⟶ T) (same : f ≫ g = g') (E : X.Modules) :
    ((Scheme.Modules.pullback g).obj E).val.obj (op ⊤) →ₛₗ[f.appTop.hom]
      ((Scheme.Modules.pullback g').obj E).val.obj (op ⊤) :=
  (((Scheme.Modules.pullbackCongr same).hom.app E).val.app (op ⊤)).hom.comp
    ((((Scheme.Modules.pullbackComp f g).hom.app E).val.app (op ⊤)).hom.comp
      (pullbackUnitTopMap f ((Scheme.Modules.pullback g).obj E)))

/-- The opaque point-section map reads as the original unit and canonical comparisons. -/
private theorem modulePointPullbackTopMap_apply {T T' : Scheme.{u}}
    {g : T ⟶ X} {g' : T' ⟶ X} (f : T' ⟶ T) (same : f ≫ g = g') (E : X.Modules)
    (v : ((Scheme.Modules.pullback g).obj E).val.obj (op ⊤)) :
    modulePointPullbackTopMap f same E v =
      ((Scheme.Modules.pullbackCongr same).hom.app E).val.app (op ⊤)
        (((Scheme.Modules.pullbackComp f g).hom.app E).val.app (op ⊤)
          (pullbackUnitTopMap f ((Scheme.Modules.pullback g).obj E) v)) := by
  unfold modulePointPullbackTopMap
  rfl

/-- Pullback of an actual slice point is the same semilinear map on its native top section. -/
private theorem modulePointPullbackOver_top {T T' : Scheme.{u}} {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (E : X.Modules) (x : ModulePoint E g) :
    modulePointTopEquiv E g' (modulePointPullbackOver t E x) =
      modulePointPullbackTopMap (g := g) (g' := g') (show T' ⟶ T from t.left)
        (Over.w t) E (modulePointTopEquiv E g x) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change T' ⟶ T at f
  change f ≫ g = g' at hf
  subst g'
  rw [modulePointPullbackTopMap_apply, pullbackUnitTopMap_apply]
  simpa only [modulePointPullbackOver, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.comp_id] using modulePointPullback_top g f E x

/-- The identity restriction of the original module presheaf fixes every section. -/
private theorem presheaf_id_apply (M : X.PresheafOfModules) (U : X.Opensᵒᵖ) (x : M.obj U) :
    M.map (𝟙 U) x = x := by
  rw [M.map_id]
  rfl

/-- On affine top sections, actual affine pullback is the original adjunction-unit map. -/
private theorem affineSectionsMap_top {T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (f : T' ⟶ T) (M : T.Modules) (x : M.val.obj (op ⊤))
    (inside : (⊤ : T'.Opens) ≤ f ⁻¹ᵁ (⊤ : T.Opens)) :
    affinePullbackSectionsMap f M ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ inside x =
      pullbackUnitTopMap f M x := by
  rw [affinePullbackSectionsMap_apply, pullbackUnitTopMap_apply]
  have hi : (homOfLE inside).op = 𝟙 (op (⊤ : T'.Opens)) := Subsingleton.elim _ _
  rw [hi]
  exact presheaf_id_apply ((Scheme.Modules.pullback f).obj M).val _ _

/-- The point pullback map carries an affine generator to its original target affine generator. -/
private theorem modulePointPullbackTopMap_affine {T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    {g : T ⟶ X} {g' : T' ⟶ X} (f : T' ⟶ T) (same : f ≫ g = g')
    (E : X.Modules) (U : X.affineOpens)
    (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (inside' : (⊤ : T'.Opens) ≤ g' ⁻¹ᵁ U.1) (x : E.val.obj (op U.1)) :
    modulePointPullbackTopMap f same E
      (affinePullbackSectionsMap g E U ⟨⊤, isAffineOpen_top _⟩ inside x) =
      affinePullbackSectionsMap g' E U ⟨⊤, isAffineOpen_top _⟩ inside' x := by
  rw [modulePointPullbackTopMap_apply,
    ← affineSectionsMap_top f ((Scheme.Modules.pullback g).obj E) _ (by simp)]
  have hc := affineSectionsMap_comp g f E U
    ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ inside (by simp) x
  exact (congrArg (fun y => ((Scheme.Modules.pullbackCongr same).hom.app E).val.app (op ⊤) y) hc).trans
    (affineSectionsMap_congr same E U ⟨⊤, isAffineOpen_top _⟩ _ inside' x)

/-- Every algebra of an affine chart supplies its actual spectrum test
map to the original scheme. No base-field-point restriction is made. -/
def sheafAffineAlgebraTest (U : X.affineOpens)
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] : Spec (.of S) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) S)) ≫ U.property.fromSpec

/-- The canonical spectrum test lies over the original affine open. -/
private theorem sheafAffineAlgebraTest_inside (U : X.affineOpens)
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] :
    (⊤ : (Spec (.of S)).Opens) ≤ sheafAffineAlgebraTest U S ⁻¹ᵁ U.1 := by
  simp only [sheafAffineAlgebraTest, Scheme.Hom.comp_preimage,
    U.property.fromSpec_preimage_self, Scheme.Hom.preimage_top, le_refl]

/-- On a free affine chart, every actual point over every coefficient
algebra has unique coordinates in that algebra. The construction uses
the actual affine pullback comparison and the original module basis. -/
def sheafAffineAlgebraPointEquiv (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] :
    ModulePoint E (sheafAffineAlgebraTest U S) ≃ (ι → S) := by
  let g := sheafAffineAlgebraTest U S
  let V : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let inside : V.1 ≤ g ⁻¹ᵁ U.1 := sheafAffineAlgebraTest_inside U S
  let A := Γ(Spec (.of S), ⊤)
  letI : Algebra Γ(X, U.1) A := (g.appLE U.1 V.1 inside).hom.toAlgebra
  let e := affinePullbackSectionsEquiv g E qc U V inside
  let h : (ι → A) ≃ (ι → S) :=
    Equiv.piCongrRight (fun _ => (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.toEquiv)
  exact (modulePointTopEquiv E g).trans
    ((e.symm.trans (b.baseChange A).equivFun).toEquiv.trans h)

/-- The inverse coordinate point is the finite basis expansion using
actual affine pullback sections and the canonical spectrum section-ring map. -/
theorem sheafAffineAlgebraPointEquiv_symm_top (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {ι : Type u} [Fintype ι]
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x : ι → S) :
    modulePointTopEquiv E (sheafAffineAlgebraTest U S)
      ((sheafAffineAlgebraPointEquiv E qc U b S).symm x) =
      ∑ i, (show Γ(Spec (.of S), ⊤) from (Scheme.ΓSpecIso (.of S)).inv (x i)) •
        affinePullbackSectionsMap (sheafAffineAlgebraTest U S) E U
          ⟨⊤, isAffineOpen_top _⟩ (sheafAffineAlgebraTest_inside U S) (b i) := by
  let g := sheafAffineAlgebraTest U S
  let V : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let inside := sheafAffineAlgebraTest_inside U S
  let A := Γ(Spec (.of S), ⊤)
  letI : Algebra Γ(X, U.1) A := (g.appLE U.1 V.1 inside).hom.toAlgebra
  change (modulePointTopEquiv E g)
    ((modulePointTopEquiv E g).symm
      (((affinePullbackSectionsEquiv g E qc U V inside).symm.trans
        (b.baseChange A).equivFun).symm (fun i => (Scheme.ΓSpecIso (.of S)).inv (x i)))) = _
  rw [Equiv.apply_symm_apply]
  change (affinePullbackSectionsEquiv g E qc U V inside)
    ((b.baseChange A).equivFun.symm (fun i => (Scheme.ΓSpecIso (.of S)).inv (x i))) = _
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, Module.Basis.baseChange_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y => (show A from (Scheme.ΓSpecIso (.of S)).inv (x i)) • y)
    (affinePullbackSectionsEquiv_unit g E qc U V inside (b i))

/-- An algebra homomorphism gives the actual slice morphism between its
spectrum tests on the original affine chart. -/
def sheafAffineAlgebraTestMap (U : X.affineOpens) {S S' : Type u}
    [CommRing S] [CommRing S'] [Algebra Γ(X, U.1) S] [Algebra Γ(X, U.1) S']
    (φ : S →ₐ[Γ(X, U.1)] S') :
    Over.mk (sheafAffineAlgebraTest U S') ⟶ Over.mk (sheafAffineAlgebraTest U S) :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) S)) ≫ U.property.fromSpec) = _
    rw [← Spec.map_comp_assoc]
    apply congrArg (fun a : Γ(X, U.1) ⟶ CommRingCat.of S' => Spec.map a ≫ U.property.fromSpec)
    ext r
    exact φ.commutes r)

/-- Actual point coordinates commute with every algebra homomorphism.
This is the semilinear normalization needed for generic specialization. -/
theorem sheafAffineAlgebraPointEquiv_natural (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1))) {S S' : Type u}
    [CommRing S] [CommRing S'] [Algebra Γ(X, U.1) S] [Algebra Γ(X, U.1) S']
    (φ : S →ₐ[Γ(X, U.1)] S') (x : ModulePoint E (sheafAffineAlgebraTest U S)) :
    sheafAffineAlgebraPointEquiv E qc U b S'
        (modulePointPullbackOver (sheafAffineAlgebraTestMap U φ) E x) =
      φ ∘ sheafAffineAlgebraPointEquiv E qc U b S x := by
  letI := Fintype.ofFinite ι
  obtain ⟨v, rfl⟩ := (sheafAffineAlgebraPointEquiv E qc U b S).symm.surjective x
  apply (sheafAffineAlgebraPointEquiv E qc U b S').symm.injective
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  apply (modulePointTopEquiv E (sheafAffineAlgebraTest U S')).injective
  rw [modulePointPullbackOver_top, sheafAffineAlgebraPointEquiv_symm_top,
    sheafAffineAlgebraPointEquiv_symm_top, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smulₛₗ]
  have hp := modulePointPullbackTopMap_affine
    (g := sheafAffineAlgebraTest U S) (g' := sheafAffineAlgebraTest U S')
    (show Spec (.of S') ⟶ Spec (.of S) from (sheafAffineAlgebraTestMap U φ).left)
    (Over.w (sheafAffineAlgebraTestMap U φ)) E U
    (sheafAffineAlgebraTest_inside U S) (sheafAffineAlgebraTest_inside U S') (b i)
  have hs := (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)) (v i)).symm
  exact congrArg₂ (fun (a : Γ(Spec (.of S'), ⊤))
    (z : ((Scheme.Modules.pullback (sheafAffineAlgebraTest U S')).obj E).val.obj (op ⊤)) => a • z) hs hp

/-- The actual all-algebra coordinate functions of an independent sheaf
natural map on a chosen free affine chart. -/
def sheafAffineCoordinateApp {E F : X.Modules} (η : SheafNaturalMap E F)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x : ι → S) : κ → S :=
  sheafAffineAlgebraPointEquiv F qcF U bF S
    (η.app (Spec (.of S)) (sheafAffineAlgebraTest U S)
      ((sheafAffineAlgebraPointEquiv E qcE U bE S).symm x))

/-- The original sheaf family in free-chart coordinates is natural on
all coefficient algebras, by actual pullback of points and its given naturality. -/
theorem sheafAffineCoordinateApp_natural {E F : X.Modules} (η : SheafNaturalMap E F)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) {S S' : Type u}
    [CommRing S] [CommRing S'] [Algebra Γ(X, U.1) S] [Algebra Γ(X, U.1) S']
    (φ : S →ₐ[Γ(X, U.1)] S') (x : ι → S) :
    φ ∘ sheafAffineCoordinateApp η qcE qcF U bE bF S x =
      sheafAffineCoordinateApp η qcE qcF U bE bF S' (φ ∘ x) := by
  let t := sheafAffineAlgebraTestMap U φ
  have hx : modulePointPullbackOver t E ((sheafAffineAlgebraPointEquiv E qcE U bE S).symm x) =
      (sheafAffineAlgebraPointEquiv E qcE U bE S').symm (φ ∘ x) := by
    apply (sheafAffineAlgebraPointEquiv E qcE U bE S').injective
    rw [sheafAffineAlgebraPointEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hn := congrArg (sheafAffineAlgebraPointEquiv F qcF U bF S')
    (η.naturality_over t ((sheafAffineAlgebraPointEquiv E qcE U bE S).symm x))
  rw [sheafAffineAlgebraPointEquiv_natural, hx] at hn
  exact hn

/-- The actual coordinate functions form the pre-existing independent
all-algebra semantic `NaturalMap`, without any coefficient or inverse field. -/
def sheafAffineCoordinateNaturalMap {E F : X.Modules} (η : SheafNaturalMap E F)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) :
    ConstrainedChanges.PolynomialNaturalMaps.NaturalMap Γ(X, U.1) ι κ where
  app S _ _ x := sheafAffineCoordinateApp η qcE qcF U bE bF S x
  naturality φ x j := congrFun (sheafAffineCoordinateApp_natural η qcE qcF U bE bF φ x) j

/-- Generic extraction reads the independent family on the spectrum of
its full polynomial algebra, rather than testing only base-ring points. -/
def sheafAffineGenericPolynomial {E F : X.Modules} (η : SheafNaturalMap E F)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) : κ → MvPolynomial ι Γ(X, U.1) :=
  sheafAffineCoordinateApp η qcE qcF U bE bF
    (MvPolynomial ι Γ(X, U.1)) MvPolynomial.X

/-- Proposition 7.9's independent degree bound: every free affine chart's
all-algebra generic extraction has total degree at most `d`. The final
classification assumes finite local freeness, which supplies these
quasi-coherence proofs and a covering family of free charts. Empty basis
indices and zero coefficient rings are permitted by the same definition. -/
def HasSheafDegreeLE (E F : X.Modules) (d : ℕ) (η : SheafNaturalMap E F) : Prop :=
  ∀ (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) (ι κ : Type u) [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (j : κ),
    (sheafAffineGenericPolynomial η qcE qcF U bE bF j).totalDegree ≤ d

/-- Evaluate the actual generic polynomial using the established
all-algebra `NaturalMap` construction. Its recovery of the original point
coordinates is supplied by the actual specialization theorem. -/
def sheafAffinePolynomialNaturalMap {E F : X.Modules} (η : SheafNaturalMap E F)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) :
    ConstrainedChanges.PolynomialNaturalMaps.NaturalMap Γ(X, U.1) ι κ :=
  ConstrainedChanges.PolynomialNaturalMaps.evaluate
    (sheafAffineGenericPolynomial η qcE qcF U bE bF)

/-- Generic extraction followed by the established all-algebra evaluation
recovers the actual original sheaf family at every chart algebra and every point. -/
theorem sheafAffinePolynomialNaturalMap_app {E F : X.Modules} (η : SheafNaturalMap E F)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x : ι → S) :
    (sheafAffinePolynomialNaturalMap η qcE qcF U bE bF).app S x =
      sheafAffineCoordinateApp η qcE qcF U bE bF S x :=
  congrArg (fun G => G.app S x)
    (ConstrainedChanges.PolynomialNaturalMaps.evaluate_extract
      (sheafAffineCoordinateNaturalMap η qcE qcF U bE bF))

/-- Generic extraction of the associated independent all-algebra family
is exactly the original sheaf natural map's actual generic-test value. -/
theorem sheafAffinePolynomialNaturalMap_extract {E F : X.Modules} (η : SheafNaturalMap E F)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) :
    ConstrainedChanges.PolynomialNaturalMaps.extract
        (sheafAffinePolynomialNaturalMap η qcE qcF U bE bF) =
      sheafAffineGenericPolynomial η qcE qcF U bE bF :=
  ConstrainedChanges.PolynomialNaturalMaps.extract_evaluate _

/-- The independent sheaf degree condition supplies the existing bounded
all-algebra semantic subtype on every free chart, without a coefficient witness. -/
def sheafAffineBoundedNaturalMap {E F : X.Modules} (η : SheafNaturalMap E F) (d : ℕ)
    (hη : HasSheafDegreeLE E F d η)
    (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) :
    BoundedPolynomialNaturalMap Γ(X, U.1) ι κ d :=
  ⟨sheafAffinePolynomialNaturalMap η qcE qcF U bE bF, fun j => by
    rw [sheafAffinePolynomialNaturalMap_extract]
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hη qcE qcF U ι κ bE bF j)⟩

section CoefficientChartTransport

variable {R : Type u} [CommRing R]
  {E : Type v} [AddCommGroup E] [Module R E]
  {F : Type w} [AddCommGroup F] [Module R F]
  {ι κ : Type u} [Finite ι] [Finite κ]

/-- Actual bases transport the original intrinsic coefficient module to
finite free coordinates. Input functionals transform contravariantly. -/
def symmetricCoefficientBasisEquiv (bE : Module.Basis ι R E) (bF : Module.Basis κ R F)
    (d : ℕ) : SymmetricCoefficientModule R E F d ≃ₗ[R]
      SymmetricCoefficientModule R (ι → R) (κ → R) d :=
  TensorProduct.congr bF.equivFun
    (DirectSum.congrLinearEquiv fun i : Fin (d + 1) =>
      symPowerCongr (ι := ULift.{u} (Fin i.val)) bE.equivFun.symm.dualMap)

/-- Free-chart readout of the original coefficient module uses the
existing actual symmetric-power polynomial comparison. -/
def symmetricCoefficientBasisPolynomialEquiv
    (bE : Module.Basis ι R E) (bF : Module.Basis κ R F) (d : ℕ) :
    SymmetricCoefficientModule R E F d ≃ₗ[R]
      (κ → MvPolynomial.restrictTotalDegree ι R d) :=
  (symmetricCoefficientBasisEquiv bE bF d).trans (symmetricCoefficientPolynomialEquiv R ι κ d)

/-- The independently defined all-algebra semantic target is reached
from intrinsic coefficients using the established extraction/evaluation theorem. -/
def symmetricCoefficientBasisNaturalEquiv
    (bE : Module.Basis ι R E) (bF : Module.Basis κ R F) (d : ℕ) :
    SymmetricCoefficientModule R E F d ≃ BoundedPolynomialNaturalMap R ι κ d :=
  (symmetricCoefficientBasisEquiv bE bF d).toEquiv.trans
    (symmetricCoefficientNaturalEquiv R ι κ d)

/-- Generic extraction retains every actual free-chart output polynomial. -/
theorem symmetricCoefficientBasisNaturalEquiv_extract
    (bE : Module.Basis ι R E) (bF : Module.Basis κ R F) (d : ℕ)
    (c : SymmetricCoefficientModule R E F d) (j : κ) :
    ConstrainedChanges.PolynomialNaturalMaps.extract
        (symmetricCoefficientBasisNaturalEquiv bE bF d c).val j =
      (symmetricCoefficientBasisPolynomialEquiv bE bF d c j).val :=
  symmetricCoefficientNaturalEquiv_extract R ι κ d (symmetricCoefficientBasisEquiv bE bF d c) j

end CoefficientChartTransport

section SheafCharts

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

/-- Actual sections of the coefficient sheaf on a free affine chart are
exactly the already independent bounded natural maps on all chart algebras. -/
def symmetricCoefficientSheaf_freeChartNaturalEquiv (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ) :
    (symmetricCoefficientSheaf E F d).val.obj (op U.1) ≃
      BoundedPolynomialNaturalMap Γ(X, U.1) ι κ d :=
  (symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d).toEquiv.trans
    (symmetricCoefficientBasisNaturalEquiv bE bF d)

/-- The free-chart semantic family extracts exactly the polynomial readout
of the original actual sheaf coefficient section. -/
theorem symmetricCoefficientSheaf_freeChartNaturalEquiv_extract (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) (j : κ) :
    ConstrainedChanges.PolynomialNaturalMaps.extract
        (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c).val j =
      (symmetricCoefficientBasisPolynomialEquiv bE bF d
        (symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d c) j).val :=
  symmetricCoefficientBasisNaturalEquiv_extract bE bF d _ j

end SheafCharts

end SHIGURE.PolynomialRealizations
