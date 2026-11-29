import Formal.SHIGURE.Part2.Schemes.AffineAlgebraIdeals
import Formal.SHIGURE.Part2.AffineBaseChange

/-! # Quotients of actual affine algebra sheaves

Algebra maps and quotients retain the original coefficient maps. Their
associated module comparisons keep the full tensor source under base change.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules
open scoped TensorProduct ChangeOfRings

universe u

namespace AffineAlgebraIdeals

variable (R : CommRingCat.{u}) (A : Type u) [CommRing A] [Algebra R A]
variable (S : CommRingCat.{u}) [Algebra R S]

/-- Forward component of the tensor/actual-algebra comparison, kept
opaque when later naturality arguments specialize its objects. -/
theorem tensorAlgebraUnderlyingIso_hom :
    (tensorAlgebraUnderlyingIso R A S).hom =
      (tensorPullbackIso R S (ModuleCat.of R A)).inv ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
          (algebraUnderlyingIso R A).hom ≫
        pullbackAlgebraUnderlyingMap (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (algebraSheaf R A) := rfl

section Maps

variable {B : Type u} [CommRing B] [Algebra R B]

/-- The original affine scheme map associated to an algebra homomorphism. -/
private def algebraSpecMap (φ : A →ₐ[R] B) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact φ.commutes r)

/-- Pulling back actual functions defines the morphism of affine algebra sheaves. -/
def algebraSheafMap (φ : A →ₐ[R] B) : algebraSheaf R A ⟶ algebraSheaf R B :=
  directImageStructureMap (algebraSpecMap R A φ)

/-- The identity algebra homomorphism induces the identity algebra-sheaf map, since its spectrum
map and direct-image structure map are identities. -/
private theorem algebraSheafMap_id :
    algebraSheafMap R A (AlgHom.id R A) = 𝟙 (algebraSheaf R A) := by
  have h : algebraSpecMap R A (AlgHom.id R A) =
      𝟙 (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  unfold algebraSheafMap
  rw [h, directImageStructureMap_id]
  rfl

/-- The sheaf map induced by a composite algebra homomorphism is the composite of the induced
sheaf maps in the same algebraic order. -/
private theorem algebraSheafMap_comp {C : Type u} [CommRing C] [Algebra R C]
    (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    algebraSheafMap R A (ψ.comp φ) = algebraSheafMap R A φ ≫ algebraSheafMap R B ψ := by
  have h : algebraSpecMap R A (ψ.comp φ) =
      algebraSpecMap R B ψ ≫ algebraSpecMap R A φ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom ψ.toRingHom) =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
    exact Spec.map_comp _ _
  unfold algebraSheafMap
  rw [h, directImageStructureMap_comp]

/-- An original algebra equivalence induces an actual algebra-sheaf isomorphism. -/
def algebraSheafIso (e : A ≃ₐ[R] B) : algebraSheaf R A ≅ algebraSheaf R B where
  hom := algebraSheafMap R A e.toAlgHom
  inv := algebraSheafMap R B e.symm.toAlgHom
  hom_inv_id := by
    rw [← algebraSheafMap_comp]
    have h : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A := by
      ext a
      exact e.symm_apply_apply a
    rw [h, algebraSheafMap_id]
  inv_hom_id := by
    rw [← algebraSheafMap_comp]
    have h : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := by
      ext b
      exact e.apply_symm_apply b
    rw [h, algebraSheafMap_id]

/-- On global sections, the actual algebra map is the original algebra homomorphism. -/
theorem algebraSectionsIso_naturality (φ : A →ₐ[R] B) :
    (moduleSpecΓFunctor (R := R)).map
        ((algebraUnderlyingFunctor (Spec R)).map (algebraSheafMap R A φ)) ≫
      (algebraSectionsIso R B).hom =
    (algebraSectionsIso R A).hom ≫ ModuleCat.ofHom φ.toLinearMap := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let x' : Γ(Spec (CommRingCat.of A), ⊤) := x
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom
      ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appLE _ _ _ x') =
    φ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom x')
  have ht : (Spec.map (CommRingCat.ofHom φ.toRingHom)).appLE ⊤ ⊤ (by simp) =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop := by
    simp [Scheme.Hom.appLE]
  rw [ht]
  exact congrArg (fun f : Γ(Spec (CommRingCat.of A), ⊤) ⟶ CommRingCat.of B => f x')
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom))

/-- Counit transport is natural before any affine algebra is specialized. -/
private theorem transportedCounit_naturality
    {C D : Type*} [Category C] [Category D] (L : C ⥤ D) (G : D ⥤ C) (adj : L ⊣ G)
    {P Q : C} {M N : D} (s : G.obj M ≅ P) (t : G.obj N ≅ Q)
    (m : M ⟶ N) (f : P ⟶ Q) (w : G.map m ≫ t.hom = s.hom ≫ f) :
    L.map f ≫ (L.map t.inv ≫ adj.counit.app N) =
      (L.map s.inv ≫ adj.counit.app M) ≫ m := by
  have wi : f ≫ t.inv = s.inv ≫ G.map m := by
    calc
      f ≫ t.inv = s.inv ≫ (s.hom ≫ f) ≫ t.inv := by simp
      _ = s.inv ≫ (G.map m ≫ t.hom) ≫ t.inv := by rw [w]
      _ = s.inv ≫ G.map m := by simp [Category.assoc]
  have hn : L.map (G.map m) ≫ adj.counit.app N = adj.counit.app M ≫ m :=
    adj.counit.naturality m
  rw [← Category.assoc, ← L.map_comp, wi, L.map_comp, Category.assoc,
    hn, ← Category.assoc]

/-- The standard underlying-module comparison preserves the original algebra maps. -/
theorem algebraUnderlyingIso_naturality (φ : A →ₐ[R] B) :
    tilde.map (ModuleCat.ofHom φ.toLinearMap) ≫ (algebraUnderlyingIso R B).hom =
      (algebraUnderlyingIso R A).hom ≫
        (algebraUnderlyingFunctor (Spec R)).map (algebraSheafMap R A φ) := by
  exact transportedCounit_naturality (tilde.functor R) (moduleSpecΓFunctor (R := R))
    tilde.adjunction (algebraSectionsIso R A) (algebraSectionsIso R B) _ _
    (algebraSectionsIso_naturality R A φ)

/-- Inverting a comparison square is a generic category calculation. -/
private theorem inverseComparisonSquare {C : Type*} [Category C]
    {P Q M N : C} (s : P ≅ Q) (t : M ≅ N) (f : P ⟶ M) (g : Q ⟶ N)
    (w : f ≫ t.hom = s.hom ≫ g) : g ≫ t.inv = s.inv ≫ f := by
  calc
    g ≫ t.inv = s.inv ≫ (s.hom ≫ g) ≫ t.inv := by simp
    _ = s.inv ≫ (f ≫ t.hom) ≫ t.inv := by rw [w]
    _ = s.inv ≫ f := by simp [Category.assoc]

/-- Three arbitrary comparison squares compose before the geometric
objects and their reconstruction maps are specialized. -/
private theorem threeComparisonSquares {C : Type*} [Category C]
    {P P' Q Q' M M' N N' : C} (s : P ≅ Q) (t : P' ≅ Q')
    (a : P ⟶ M) (b : P' ⟶ M') (c : M ⟶ N) (d : M' ⟶ N')
    (f : P ⟶ P') (g : Q ⟶ Q') (h : M ⟶ M') (k : N ⟶ N')
    (w₁ : f ≫ t.hom = s.hom ≫ g) (w₂ : f ≫ b = a ≫ h) (w₃ : h ≫ d = c ≫ k) :
    g ≫ (t.inv ≫ b ≫ d) = (s.inv ≫ a ≫ c) ≫ k := by
  have wi := inverseComparisonSquare s t f g w₁
  calc
    g ≫ (t.inv ≫ b ≫ d) = (g ≫ t.inv) ≫ b ≫ d := by simp [Category.assoc]
    _ = (s.inv ≫ f) ≫ b ≫ d := by rw [wi]
    _ = s.inv ≫ (f ≫ b) ≫ d := by simp [Category.assoc]
    _ = s.inv ≫ (a ≫ h) ≫ d := by rw [w₂]
    _ = (s.inv ≫ a) ≫ (h ≫ d) := by simp [Category.assoc]
    _ = (s.inv ≫ a) ≫ (c ≫ k) := by rw [w₃]
    _ = (s.inv ≫ a ≫ c) ≫ k := by simp [Category.assoc]

/-- A functor sends a commutative square to the square of the four mapped arrows. -/
private theorem mapComparisonSquare {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {P P' Q Q' : C} (f : P ⟶ P') (a : P ⟶ Q) (b : P' ⟶ Q')
    (g : Q ⟶ Q') (w : f ≫ b = a ≫ g) : F.map f ≫ F.map b = F.map a ≫ F.map g := by
  rw [← F.map_comp, w, F.map_comp]

/-- Naturality of a composite comparison is proved with all functors
and objects abstract, before instantiating any actual scheme pullback. -/
private theorem compositeComparison_naturality
    {C D E H K J : Type*} [Category C] [Category D] [Category E]
    [Category H] [Category K] [Category J]
    (L : C ⥤ D) (T : C ⥤ E) (L' : E ⥤ H) (P : D ⥤ H)
    (U : K ⥤ D) (Q : K ⥤ J) (V : J ⥤ H)
    (α : L ⋙ P ≅ T ⋙ L') (β : U ⋙ P ⟶ Q ⋙ V)
    {c d : C} {a b : K} (s : L.obj c ≅ U.obj a) (t : L.obj d ≅ U.obj b)
    (f : c ⟶ d) (g : a ⟶ b) (w : L.map f ≫ t.hom = s.hom ≫ U.map g) :
    (T ⋙ L').map f ≫ ((α.app d).inv ≫ P.map t.hom ≫ β.app b) =
      ((α.app c).inv ≫ P.map s.hom ≫ β.app a) ≫ (Q ⋙ V).map g :=
  threeComparisonSquares (α.app c) (α.app d) (P.map s.hom) (P.map t.hom)
    (β.app a) (β.app b) ((L ⋙ P).map f) ((T ⋙ L').map f)
    ((U ⋙ P).map g) ((Q ⋙ V).map g) (α.hom.naturality f)
    (mapComparisonSquare P (L.map f) s.hom t.hom (U.map g) w) (β.naturality g)

/-- The canonical actual algebra-pullback comparison carries tensor
extension of every original algebra map to its actual pulled-back map. -/
theorem tensorAlgebraUnderlyingIso_naturality (φ : A →ₐ[R] B) :
    tilde.map (ModuleCat.ofHom (φ.toLinearMap.baseChange S)) ≫
        (tensorAlgebraUnderlyingIso R B S).hom =
      (tensorAlgebraUnderlyingIso R A S).hom ≫
        (algebraUnderlyingFunctor (Spec S)).map
          ((pullbackAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
            (algebraSheafMap R A φ)) := by
  rw [tensorAlgebraUnderlyingIso_hom R B S, tensorAlgebraUnderlyingIso_hom R A S]
  exact compositeComparison_naturality
    (tilde.functor R) (tensorCoefficientFunctor R S) (tilde.functor S)
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (algebraUnderlyingFunctor (Spec R))
    (pullbackAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (algebraUnderlyingFunctor (Spec S)) (tensorPullbackNatIso R S)
    (pullbackAlgebraUnderlyingComparison (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (algebraUnderlyingIso R A) (algebraUnderlyingIso R B)
    (ModuleCat.ofHom φ.toLinearMap) (algebraSheafMap R A φ)
    (algebraUnderlyingIso_naturality R A φ)

end Maps

/-- The actual quasi-coherent quotient algebra sheaf. -/
def quotientSheaf (I : Ideal A) : Under (Spec R).sheaf := algebraSheaf R (A ⧸ I)

/-- The actual quotient algebra is quasi-coherent, without finiteness assumptions. -/
theorem quotientSheaf_quasiCoherent (I : Ideal A) :
    IsQuasiCoherentSheafAlgebra (quotientSheaf R A I) :=
  algebraSheaf_quasiCoherent R (A ⧸ I)

/-- The quotient map is the actual functions map induced by `A → A/I`. -/
def quotientMap (I : Ideal A) : algebraSheaf R A ⟶ quotientSheaf R A I :=
  algebraSheafMap R A (Ideal.Quotient.mkₐ R I)

/-- The actual quotient's underlying module is the associated quotient module. -/
def quotientUnderlyingIso (I : Ideal A) :
    tilde (ModuleCat.of R (A ⧸ I)) ≅ algebraUnderlyingModule (quotientSheaf R A I) :=
  algebraUnderlyingIso R (A ⧸ I)

/-- The actual algebra quotient map has the original quotient linear map. -/
theorem quotientMap_underlying (I : Ideal A) :
    tilde.map (ModuleCat.ofHom (Ideal.Quotient.mkₐ R I).toLinearMap) ≫
        (quotientUnderlyingIso R A I).hom =
      (algebraUnderlyingIso R A).hom ≫
        (algebraUnderlyingFunctor (Spec R)).map (quotientMap R A I) :=
  algebraUnderlyingIso_naturality R A (Ideal.Quotient.mkₐ R I)

/-- The ideal source is killed by the actual quotient map. -/
theorem idealInclusion_quotientMap (I : Ideal A) :
    idealInclusion R A I ≫ (algebraUnderlyingFunctor (Spec R)).map (quotientMap R A I) = 0 := by
  have h : ModuleCat.ofHom (I.subtype.restrictScalars R) ≫
      ModuleCat.ofHom (Ideal.Quotient.mkₐ R I).toLinearMap = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr i.property
  unfold idealInclusion
  rw [Category.assoc, ← quotientMap_underlying, ← Category.assoc]
  have hh := congrArg (fun k => (tilde.functor R).map k ≫ (quotientUnderlyingIso R A I).hom) h
  simpa only [Functor.map_comp, Functor.map_zero, zero_comp] using hh

/-- The actual affine tensor spectrum supplies the algebra-pullback comparison. -/
def algebraPullbackIso :
    (pullbackAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (algebraSheaf R A) ≅
      algebraSheaf S (S ⊗[R] A) :=
  squareAlgebraIso (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R S A)).flip

/-- Quotient and arbitrary affine base change commute as actual algebra sheaves. -/
def quotientPullbackIso (I : Ideal A) :
    (pullbackAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (quotientSheaf R A I) ≅
      quotientSheaf S (S ⊗[R] A) (SHIGURE.baseChangeIdeal (R := R) S I) :=
  algebraPullbackIso R (A ⧸ I) S ≪≫ algebraSheafIso S _ (SHIGURE.baseChangeQuotient (R := R) S I)

/-- The pulled-back actual quotient map is the tensor of its original
coefficient map under the canonical ambient comparisons. -/
theorem quotientMap_pullback_underlying (I : Ideal A) :
    tilde.map (ModuleCat.ofHom ((Ideal.Quotient.mkₐ R I).toLinearMap.baseChange S)) ≫
        (tensorAlgebraUnderlyingIso R (A ⧸ I) S).hom =
      (tensorAlgebraUnderlyingIso R A S).hom ≫
        (algebraUnderlyingFunctor (Spec S)).map
          ((pullbackAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
            (quotientMap R A I)) :=
  tensorAlgebraUnderlyingIso_naturality R A S (Ideal.Quotient.mkₐ R I)

/-- On affine open immersions, the same full tensor source computes literal restriction. -/
def tensorRestrictIso
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))] (M : ModuleCat R) :
    (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (tilde M) ≅
      tilde (ModuleCat.of S (S ⊗[R] M)) :=
  (restrictFunctorIsoPullback _).app (tilde M) ≪≫ tensorPullbackIso R S M

/-- Restricting an ideal to an affine open retains its tensor source. -/
def idealRestrictIso
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))] (I : Ideal A) :
    (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (idealModule R A I) ≅
      tilde (ModuleCat.of S (S ⊗[R] I)) :=
  tensorRestrictIso R S (ModuleCat.of R I)

/-- Literal restriction has the same original coefficient inclusion. -/
theorem tensorRestrictIso_naturality
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))]
    {M N : ModuleCat R} (g : M ⟶ N) :
    (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map (tilde.map g) ≫
        (tensorRestrictIso R S N).hom =
      (tensorRestrictIso R S M).hom ≫ tilde.map (ModuleCat.ofHom (g.hom.baseChange S)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have hn : (restrictFunctor f).map (tilde.map g) ≫
      ((restrictFunctorIsoPullback f).app (tilde N)).hom =
    ((restrictFunctorIsoPullback f).app (tilde M)).hom ≫
      (Scheme.Modules.pullback f).map (tilde.map g) :=
    (restrictFunctorIsoPullback f).hom.naturality (tilde.map g)
  unfold tensorRestrictIso
  simp only [Iso.trans_hom]
  rw [← Category.assoc, hn, Category.assoc, tensorPullbackIso_naturality R S g,
    ← Category.assoc]

/-- Principal localization is the corresponding literal open restriction. -/
def idealLocalizationIso (r : R) (I : Ideal A) :
    (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).obj
        (idealModule R A I) ≅
      tilde (ModuleCat.of (Localization.Away r) (Localization.Away r ⊗[R] I)) :=
  idealRestrictIso R A (CommRingCat.of (Localization.Away r)) I

/-- The ambient algebra module on an affine open is the associated
module of its tensor coefficient algebra. -/
def restrictAlgebraUnderlyingIso
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))] :
    tilde (ModuleCat.of S (S ⊗[R] A)) ≅
      (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
        (algebraUnderlyingModule (algebraSheaf R A)) :=
  (tensorRestrictIso R S (ModuleCat.of R A)).symm ≪≫
    (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapIso
      (algebraUnderlyingIso R A)

/-- Literal affine-open restriction preserves the original tensor inclusion. -/
theorem idealRestrictInclusion_eq
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))] (I : Ideal A) :
    (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map (idealInclusion R A I) =
      (idealRestrictIso R A S I).hom ≫
        tilde.map (ModuleCat.ofHom ((I.subtype.restrictScalars R).baseChange S)) ≫
          (restrictAlgebraUnderlyingIso R A S).hom := by
  have h := tensorRestrictIso_naturality R S (ModuleCat.ofHom (I.subtype.restrictScalars R))
  have h' := congrArg (fun k => k ≫ (tensorRestrictIso R S (ModuleCat.of R A)).inv ≫
    (restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
      (algebraUnderlyingIso R A).hom) h
  unfold idealInclusion idealRestrictIso restrictAlgebraUnderlyingIso
  simpa only [Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc] using h'

/-- Every affine open of the original spectrum has the same full tensor source. -/
def idealAffineOpenIso (I : Ideal A) (U : (Spec R).affineOpens) :
    let T := Γ(Spec R, U.1)
    let a : R ⟶ T := Spec.preimage U.2.fromSpec
    letI : Algebra R T := a.hom.toAlgebra
    (restrictFunctor U.2.fromSpec).obj (idealModule R A I) ≅
      tilde (ModuleCat.of T (T ⊗[R] I)) := by
  let T := Γ(Spec R, U.1)
  let a : R ⟶ T := Spec.preimage U.2.fromSpec
  letI : Algebra R T := a.hom.toAlgebra
  have h : Spec.map a = U.2.fromSpec := Spec.map_preimage _
  have ha : CommRingCat.ofHom (algebraMap R T) = a := by
    ext r
    rfl
  have h' : Spec.map (CommRingCat.ofHom (algebraMap R T)) = U.2.fromSpec := by rw [ha, h]
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R T))) := h'.symm ▸ inferInstance
  exact ((restrictFunctorCongr h').app (idealModule R A I)).symm ≪≫ idealRestrictIso R A T I

end AffineAlgebraIdeals

end SHIGURE.SchemeDescent
