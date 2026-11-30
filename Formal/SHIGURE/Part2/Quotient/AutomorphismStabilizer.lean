import Formal.SHIGURE.Part2.Quotient.AutomorphismGeometry
import Formal.SHIGURE.Part2.Quotient.SchemeStabilizers
import Formal.SHIGURE.Part2.Quotient.BasedPointIsomorphisms
import Mathlib.Algebra.Group.Pi.Lemmas

/-! # Actual chosen-frame automorphism and stabilizer comparison

Section 6.4 compares native automorphism and stabilizer group functors.

## Implementation notes

Carrier conjugation is a composition of existing multiplicative
isomorphisms, retaining the standard `Aut` multiplication and right frame
change action. Every construction is made on arbitrary slice tests.
-/

namespace SHIGURE.RealizationFamilies.Quotient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open SHIGURE.MinimalScheme
open scoped CategoryTheory.MonObj
noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
variable {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}

/-- Coordinate evaluation is a homomorphism for the actual product of carrier groups. -/
private def productEvalHom {S : Type*} (G : S → Type*) [∀ s, Group (G s)] (s : S) :
    (∀ s, G s) →* G s where
  toFun a := a s
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Conjugation by the actual pulled basis gives each free-carrier automorphism homomorphism. -/
def basedCarrierConjugationHom (E : Marked.SchemeBasedRealization P rank b) (A : Over T) (s : sig.SortType) :
    Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization) →*
      Aut (Marked.freeModuleSheaf A.left (rank s)) :=
  (Aut.autMulEquivOfIso ((basedRealizationPullback P rank E A.hom).basis s).symm).toMonoidHom.comp
    ((productEvalHom (fun s => Aut ((Scheme.Modules.pullback A.hom).obj (E.realization.obj.carrier s))) s).comp
      (realizationAutCarriersHom P rank E.realization A.hom))

/-- The full family of actual free-carrier conjugations. -/
def basedAutFreeHom (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization) →*
      (∀ s, Aut (Marked.freeModuleSheaf A.left (rank s))) :=
  Pi.monoidHom (basedCarrierConjugationHom P rank E A)

omit [Finite sig.SortType] in
/-- The actual conjugated forward carrier map has the standard basis-output-inverse formula. -/
theorem basedAutFreeHom_hom (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) (s) :
    (basedAutFreeHom P rank E A a s).hom =
      ((basedRealizationPullback P rank E A.hom).basis s).hom ≫ a.hom.hom.onSort s ≫
        ((basedRealizationPullback P rank E A.hom).basis s).inv := rfl

/-- Reading actual free conjugations as their native general linear matrices is multiplicative. -/
def basedAutMatrixHom (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization) →*
      (∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(A.left, ⊤)) :=
  Pi.monoidHom fun s =>
    (freeSheafAutomorphismMulEquiv A.left (rank s)).toMonoidHom.comp
      (basedCarrierConjugationHom P rank E A s)

/-- The matrix-point bijection of the native frame group has exactly its ordinary underlying classifier. -/
private theorem frameGroupPointsMulEquiv_toEquiv (A : Over (Spec (CommRingCat.of k))) :
    (frameGroupPointsMulEquiv (sig := sig) rank A).toEquiv = frameGroupPoints rank A := rfl

/-- A chosen frame identifies actual automorphisms with native frame-group test points. -/
@[irreducible] def basedAutFrameGroupHom (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization) →*
      ((Over.map b).obj A ⟶ (frameGroup (k := k) (sig := sig) rank).X) :=
  (frameGroupPointsMulEquiv rank ((Over.map b).obj A)).symm.toMonoidHom.comp (basedAutMatrixHom P rank E A)

/-- The protected native point homomorphism applies the original multiplicative frame classifier to the conjugated matrices. -/
private theorem basedAutFrameGroupHom_apply (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) :
    basedAutFrameGroupHom P rank E A a =
      (frameGroupPointsMulEquiv rank ((Over.map b).obj A)).symm (basedAutMatrixHom P rank E A a) := by
  unfold basedAutFrameGroupHom
  rfl

/-- Every actual frame-group image has precisely the conjugated carrier matrices. -/
theorem basedAutFrameGroupHom_points (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) :
    frameGroupPoints rank ((Over.map b).obj A) (basedAutFrameGroupHom P rank E A a) =
      basedAutMatrixHom P rank E A a := by
  rw [basedAutFrameGroupHom_apply]
  have h := (frameGroupPointsMulEquiv rank ((Over.map b).obj A)).apply_symm_apply (basedAutMatrixHom P rank E A a)
  change (frameGroupPointsMulEquiv rank ((Over.map b).obj A)).toEquiv
    ((frameGroupPointsMulEquiv rank ((Over.map b).obj A)).symm (basedAutMatrixHom P rank E A a)) =
      basedAutMatrixHom P rank E A a at h
  rw [frameGroupPointsMulEquiv_toEquiv] at h
  exact h

/-- The original frame-group coordinate classifier evaluates an actual free-automorphism point on arbitrary slice tests. -/
private theorem frameGroupPoint_points_over (A : Over T)
    (g : ∀ s, Aut (Marked.freeModuleSheaf A.left (rank s))) :
    frameGroupPoints rank ((Over.map b).obj A) (frameGroupPoint rank (A.hom ≫ b) g) =
      fun s => freeSheafAutomorphismEquiv A.left (rank s) (g s) := by
  rcases A with ⟨U, ⟨⟨⟩⟩, f⟩
  unfold frameGroupPoint
  exact (frameGroupPoints rank (Over.mk (f ≫ b))).apply_symm_apply _

/-- The native frame-group image is exactly the coefficient point of the original free-carrier conjugations. -/
theorem basedAutFrameGroupHom_eq_frameGroupPoint (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) :
    basedAutFrameGroupHom P rank E A a =
      frameGroupPoint rank (A.hom ≫ b) (basedAutFreeHom P rank E A a) := by
  apply (frameGroupPoints rank ((Over.map b).obj A)).injective
  rw [basedAutFrameGroupHom_points]
  rw [frameGroupPoint_points_over]
  rfl

/-- An actual automorphism is a marking-preserving isomorphism between its basis and the conjugately changed basis. -/
def basedAutChangeMarkedIso (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) :
    basedMarkedRealization P rank (basedRealizationPullback P rank E A.hom) ≅
      basedMarkedRealization P rank
        (changeBasedFrame P rank (basedRealizationPullback P rank E A.hom) (basedAutFreeHom P rank E A a)) := by
  apply basedMarkedIsoOfRealizationIso P rank _ _ a
  intro s
  change ((basedRealizationPullback P rank E A.hom).basis s).hom ≫ a.hom.hom.onSort s =
    (basedAutFreeHom P rank E A a s).hom ≫ ((basedRealizationPullback P rank E A.hom).basis s).hom
  rw [basedAutFreeHom_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The conjugated native group element fixes the actual original coefficient point on every test scheme. -/
theorem basedAutFrameGroupHom_fixes (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) :
    basedAutFrameGroupHom P rank E A a ∈
      stabilizerPointSubgroup (basedAction P rank) b (basedPoint P rank E) A := by
  change CartesianMonoidalCategory.lift (stabilizerTestPoint b (basedPoint P rank E) A)
      (basedAutFrameGroupHom P rank E A a) ≫ (basedAction P rank).action =
    stabilizerTestPoint b (basedPoint P rank E) A
  rw [stabilizerTestPoint, basedPoint_pullback, basedAutFrameGroupHom_eq_frameGroupPoint]
  exact (basedAction_onFrames P rank (basedRealizationPullback P rank E A.hom)
    (basedAutFreeHom P rank E A a)).trans
      (basedPoint_eq_of_markedIso P rank _ _ (basedAutChangeMarkedIso P rank E A a)).symm

/-- The full homomorphism into the actual stabilizer subgroup on a slice test. -/
def basedAutStabilizerHom (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization) →*
      stabilizerPointSubgroup (basedAction P rank) b (basedPoint P rank E) A where
  toFun a := ⟨basedAutFrameGroupHom P rank E A a, basedAutFrameGroupHom_fixes P rank E A a⟩
  map_one' := Subtype.ext (basedAutFrameGroupHom P rank E A).map_one
  map_mul' a c := Subtype.ext ((basedAutFrameGroupHom P rank E A).map_mul a c)

/-- The stabilizer homomorphism retains exactly its original native group point. -/
theorem basedAutStabilizerHom_val (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) :
    (basedAutStabilizerHom P rank E A a).val = basedAutFrameGroupHom P rank E A a := rfl

omit [Finite sig.SortType] in
/-- Conjugation by a chosen basis detects every actual realization automorphism. -/
theorem basedAutFreeHom_injective (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Function.Injective (basedAutFreeHom P rank E A) := by
  intro a c h
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  have hs := congrArg (fun g : ∀ s, Aut (Marked.freeModuleSheaf A.left (rank s)) => (g s).hom) h
  dsimp only at hs
  rw [basedAutFreeHom_hom, basedAutFreeHom_hom] at hs
  apply (cancel_epi ((basedRealizationPullback P rank E A.hom).basis s).hom).mp
  apply (cancel_mono ((basedRealizationPullback P rank E A.hom).basis s).inv).mp
  simpa only [Category.assoc] using hs

/-- Reading conjugated automorphisms as native frame-group points is faithful. -/
theorem basedAutFrameGroupHom_injective (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Function.Injective (basedAutFrameGroupHom P rank E A) := by
  intro a c h
  apply basedAutFreeHom_injective P rank E A
  have hm := congrArg (frameGroupPoints rank ((Over.map b).obj A)) h
  rw [basedAutFrameGroupHom_points, basedAutFrameGroupHom_points] at hm
  funext s
  apply (freeSheafAutomorphismEquiv A.left (rank s)).injective
  exact congrFun hm s

/-- The full native automorphism-to-stabilizer homomorphism is injective. -/
theorem basedAutStabilizerHom_injective (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Function.Injective (basedAutStabilizerHom P rank E A) := by
  intro a c h
  exact basedAutFrameGroupHom_injective P rank E A (congrArg Subtype.val h)

/-- Every native stabilizer element is an actual structure-preserving realization automorphism. -/
theorem basedAutStabilizerHom_surjective (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Function.Surjective (basedAutStabilizerHom P rank E A) := by
  intro g
  let B := basedRealizationPullback P rank E A.hom
  let gm := frameGroupPoints rank ((Over.map b).obj A) g.val
  let ga : ∀ s, Aut (Marked.freeModuleSheaf A.left (rank s)) :=
    fun s => (freeSheafAutomorphismEquiv A.left (rank s)).symm (gm s)
  have hgpoint : frameGroupPoint rank (A.hom ≫ b) ga = g.val := by
    apply (frameGroupPoints rank ((Over.map b).obj A)).injective
    rw [frameGroupPoint_points_over]
    funext s
    exact (freeSheafAutomorphismEquiv A.left (rank s)).apply_symm_apply (gm s)
  have hbase : stabilizerTestPoint b (basedPoint P rank E) A = basedPoint P rank B :=
    basedPoint_pullback P rank E A.hom
  have hfixed := g.property
  change CartesianMonoidalCategory.lift (stabilizerTestPoint b (basedPoint P rank E) A) g.val ≫
    (basedAction P rank).action = stabilizerTestPoint b (basedPoint P rank E) A at hfixed
  rw [hbase, ← hgpoint, basedAction_onFrames] at hfixed
  obtain ⟨mi⟩ := (basedPoint_eq_iff_nonempty_markedIso P rank B (changeBasedFrame P rank B ga)).mp hfixed.symm
  let a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization) :=
    basedMarkedIsoRealization P rank B (changeBasedFrame P rank B ga) mi
  refine ⟨a, ?_⟩
  apply Subtype.ext
  apply (frameGroupPoints rank ((Over.map b).obj A)).injective
  rw [basedAutStabilizerHom_val, basedAutFrameGroupHom_points]
  funext s
  have hmark := basedMarkedIsoRealization_preserves P rank B (changeBasedFrame P rank B ga) mi s
  have hc : basedAutFreeHom P rank E A a s = ga s := by
    apply Iso.ext
    rw [basedAutFreeHom_hom]
    change (B.basis s).hom ≫ a.hom.hom.onSort s ≫ (B.basis s).inv = (ga s).hom
    have hm : (B.basis s).hom ≫ a.hom.hom.onSort s = (ga s).hom ≫ (B.basis s).hom := hmark
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ (B.basis s).inv) hm).trans
      (by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  change freeSheafAutomorphismEquiv A.left (rank s) (basedAutFreeHom P rank E A a s) = gm s
  rw [hc]
  exact (freeSheafAutomorphismEquiv A.left (rank s)).apply_symm_apply (gm s)

/-- The actual automorphism group and actual fixing subgroup agree multiplicatively on every slice test. -/
def basedAutStabilizerEquiv (E : Marked.SchemeBasedRealization P rank b) (A : Over T) :
    Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization) ≃*
      stabilizerPointSubgroup (basedAction P rank) b (basedPoint P rank E) A :=
  MulEquiv.ofBijective (basedAutStabilizerHom P rank E A)
    ⟨basedAutStabilizerHom_injective P rank E A, basedAutStabilizerHom_surjective P rank E A⟩

/-- The chosen-frame comparison uses the existing standard automorphism and right-frame-group products. -/
theorem basedAutStabilizerEquiv_mul (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a c : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) :
    basedAutStabilizerEquiv P rank E A (a * c) =
      basedAutStabilizerEquiv P rank E A a * basedAutStabilizerEquiv P rank E A c :=
  (basedAutStabilizerEquiv P rank E A).map_mul a c

/-- Canonical free-source inverse comparisons commute with actual equality transport. -/
private theorem freeBasis_inv_congr {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g) (n : ℕ) :
    (freeModuleSheafPullbackIso f n).inv ≫
      (Scheme.Modules.pullbackCongr h).hom.app (Marked.freeModuleSheaf X n) =
      (freeModuleSheafPullbackIso g n).inv := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact Category.comp_id _

/-- A global actual basis pulls coherently through an arbitrary slice triangle. -/
private theorem moduleBasis_pullback_over {X U V : Scheme.{u}} {f : U ⟶ X} {g : V ⟶ X}
    (t : Over.mk g ⟶ Over.mk f) (M : X.Modules) (n : ℕ) (c : Marked.freeModuleSheaf X n ≅ M) :
    (freeModuleSheafPullbackIso t.left n).inv ≫
      (Scheme.Modules.pullback t.left).map
        ((freeModuleSheafPullbackIso f n).inv ≫ (Scheme.Modules.pullback f).map c.hom) ≫
      (Scheme.Modules.pullbackComp t.left f).hom.app M ≫
      (Scheme.Modules.pullbackCongr (Over.w t)).hom.app M =
      (freeModuleSheafPullbackIso g n).inv ≫ (Scheme.Modules.pullback g).map c.hom := by
  have hc := (Scheme.Modules.pullbackComp t.left f).hom.naturality c.hom
  have hg := (Scheme.Modules.pullbackCongr (Over.w t)).hom.naturality c.hom
  calc
    _ = ((freeModuleSheafPullbackIso t.left n).inv ≫
          (Scheme.Modules.pullback t.left).map (freeModuleSheafPullbackIso f n).inv ≫
          (Scheme.Modules.pullbackComp t.left f).hom.app (Marked.freeModuleSheaf X n)) ≫
        (Scheme.Modules.pullback (t.left ≫ f)).map c.hom ≫
          (Scheme.Modules.pullbackCongr (Over.w t)).hom.app M := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun z => (freeModuleSheafPullbackIso t.left n).inv ≫
          (Scheme.Modules.pullback t.left).map (freeModuleSheafPullbackIso f n).inv ≫ z ≫
            (Scheme.Modules.pullbackCongr (Over.w t)).hom.app M) hc
    _ = (freeModuleSheafPullbackIso (t.left ≫ f) n).inv ≫
        (Scheme.Modules.pullback (t.left ≫ f)).map c.hom ≫
          (Scheme.Modules.pullbackCongr (Over.w t)).hom.app M := by
      exact congrArg (fun z : Marked.freeModuleSheaf V n ⟶
          (Scheme.Modules.pullback (t.left ≫ f)).obj (Marked.freeModuleSheaf X n) =>
        z ≫ (Scheme.Modules.pullback (t.left ≫ f)).map c.hom ≫
          (Scheme.Modules.pullbackCongr (Over.w t)).hom.app M)
        (freeModuleSheafPullbackIso_inv_comp f t.left n)
    _ = ((freeModuleSheafPullbackIso (t.left ≫ f) n).inv ≫
        (Scheme.Modules.pullbackCongr (Over.w t)).hom.app (Marked.freeModuleSheaf X n)) ≫
          (Scheme.Modules.pullback g).map c.hom := by
      simpa only [Category.assoc] using
        congrArg (fun z => (freeModuleSheafPullbackIso (t.left ≫ f) n).inv ≫ z) hg
    _ = _ :=
      congrArg (fun z : Marked.freeModuleSheaf V n ⟶
          (Scheme.Modules.pullback g).obj (Marked.freeModuleSheaf X n) =>
        z ≫ (Scheme.Modules.pullback g).map c.hom)
        (freeBasis_inv_congr (X := X) (Y := V) (f := t.left ≫ f) (g := g) (Over.w t) n)

/-- The actual module comparison attached to a slice triangle. -/
private def moduleOverComparison {X U V : Scheme.{u}} {f : U ⟶ X} {g : V ⟶ X}
    (t : Over.mk g ⟶ Over.mk f) (M : X.Modules) :
    (Scheme.Modules.pullback t.left).obj ((Scheme.Modules.pullback f).obj M) ≅
      (Scheme.Modules.pullback g).obj M :=
  (Scheme.Modules.pullbackComp t.left f).app M ≪≫
    (Scheme.Modules.pullbackCongr (Over.w t)).app M

/-- Express pullback of a free basis as an equality of module isomorphisms. -/
private theorem moduleBasis_iso_over {X U V : Scheme.{u}} {f : U ⟶ X} {g : V ⟶ X}
    (t : Over.mk g ⟶ Over.mk f) (M : X.Modules) (n : ℕ) (c : Marked.freeModuleSheaf X n ≅ M) :
    (freeModuleSheafPullbackIso g n).symm ≪≫ (Scheme.Modules.pullback g).mapIso c =
      (freeModuleSheafPullbackIso t.left n).symm ≪≫
        (Scheme.Modules.pullback t.left).mapIso
          ((freeModuleSheafPullbackIso f n).symm ≪≫ (Scheme.Modules.pullback f).mapIso c) ≪≫
        moduleOverComparison t M := by
  obtain ⟨l, w, rfl⟩ := Over.homMk_surjective t
  change V ⟶ U at l
  change l ≫ f = g at w
  subst g
  apply Iso.ext
  exact (moduleBasis_pullback_over (f := f) (g := l ≫ f) (Over.homMk l rfl) M n c).symm

/-- A module automorphism with the pulled map is conjugation by the slice comparison. -/
private theorem moduleAut_iso_over {X U V : Scheme.{u}} {f : U ⟶ X} {g : V ⟶ X}
    (t : Over.mk g ⟶ Over.mk f) (M : X.Modules)
    (a : Aut ((Scheme.Modules.pullback f).obj M)) (d : Aut ((Scheme.Modules.pullback g).obj M))
    (hd : d.hom = homMapPullbackOver t a.hom) :
    d = (moduleOverComparison t M).symm ≪≫
      (Scheme.Modules.pullback t.left).mapIso a ≪≫ moduleOverComparison t M := by
  obtain ⟨l, w, rfl⟩ := Over.homMk_surjective t
  change V ⟶ U at l
  change l ≫ f = g at w
  subst g
  apply Iso.ext
  simpa only [homMapPullbackOver, homMapPullback, moduleOverComparison, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Category.assoc] using hd

omit [Finite sig.SortType] in
/-- The actual pulled basis has precisely the canonical free and target comparisons on every slice morphism. -/
private theorem basedTestBasis_natural (E : Marked.SchemeBasedRealization P rank b)
    {A B : Over T} (t : A ⟶ B) (s : sig.SortType) :
    (basedRealizationPullback P rank E A.hom).basis s =
      (freeModuleSheafPullbackIso t.left (rank s)).symm ≪≫
        (Scheme.Modules.pullback t.left).mapIso ((basedRealizationPullback P rank E B.hom).basis s) ≪≫
          moduleOverComparison t (E.realization.obj.carrier s) :=
  moduleBasis_iso_over t (E.realization.obj.carrier s) (rank s) (E.basis s)

omit [Finite sig.SortType] in
/-- Pullback of actual realization automorphisms has the same original carrier comparison as actual module pullback. -/
private theorem realizationCarrierAut_pull (E : SchemeRealization P rank b)
    {A B : Over T} (t : A ⟶ B)
    (a : Aut ((schemeRealizationPullback P rank b B.hom).obj E)) (s) :
    realizationAutCarriersHom P rank E A.hom (pullRealizationIsoOver P rank E E t a) s =
      (moduleOverComparison t (E.obj.carrier s)).symm ≪≫
        (Scheme.Modules.pullback t.left).mapIso (realizationAutCarriersHom P rank E B.hom a s) ≪≫
          moduleOverComparison t (E.obj.carrier s) :=
  moduleAut_iso_over t (E.obj.carrier s) (realizationAutCarriersHom P rank E B.hom a s)
    (realizationAutCarriersHom P rank E A.hom (pullRealizationIsoOver P rank E E t a) s)
    (pullRealizationIsoOver_onSort P rank E E t a s)

/-- The native categorical conjugation equivalence has the original conjugated forward morphism. -/
private theorem autConjugation_hom {C : Type*} [Category C] {X Y : C} (h : X ≅ Y) (a : Aut X) :
    (Aut.autMulEquivOfIso h a).hom = h.inv ≫ a.hom ≫ h.hom := rfl

/-- Conjugating two transported actual module isomorphisms cancels their common target comparison. -/
private theorem conjugation_transport {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {L M : C} {L' M' : D} (l : L' ≅ F.obj L) (m : F.obj M ≅ M')
    (c : L ≅ M) (a : Aut M) :
    Aut.autMulEquivOfIso (l ≪≫ F.mapIso c ≪≫ m).symm (m.symm ≪≫ F.mapIso a ≪≫ m) =
      l ≪≫ F.mapIso (Aut.autMulEquivOfIso c.symm a) ≪≫ l.symm := by
  apply Iso.ext
  simp only [autConjugation_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

omit [Finite sig.SortType] in
/-- The free-carrier conjugation is exactly the actual original carrier automorphism in that basis. -/
private theorem basedAutFreeHom_apply (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) (s) :
    basedAutFreeHom P rank E A a s =
      Aut.autMulEquivOfIso ((basedRealizationPullback P rank E A.hom).basis s).symm
        (realizationAutCarriersHom P rank E.realization A.hom a s) := rfl

omit [Finite sig.SortType] in
/-- Chosen-frame conjugation commutes with every actual test-scheme pullback. -/
private theorem basedAutFreeHom_pull (E : Marked.SchemeBasedRealization P rank b)
    {A B : Over T} (t : A ⟶ B)
    (a : Aut ((schemeRealizationPullback P rank b B.hom).obj E.realization)) (s) :
    basedAutFreeHom P rank E A (pullRealizationIsoOver P rank E.realization E.realization t a) s =
      freeSheafAutomorphismPullback t.left (rank s) (basedAutFreeHom P rank E B a s) := by
  let M := (Scheme.Modules.pullback A.hom).obj (E.realization.obj.carrier s)
  have hb := basedTestBasis_natural P rank E (A := A) (B := B) t s
  have ha := realizationCarrierAut_pull P rank E.realization (A := A) (B := B) t a s
  calc
    _ = Aut.autMulEquivOfIso ((basedRealizationPullback P rank E A.hom).basis s).symm
        (realizationAutCarriersHom P rank E.realization A.hom
          (pullRealizationIsoOver P rank E.realization E.realization t a) s) :=
      basedAutFreeHom_apply P rank E A _ s
    _ = Aut.autMulEquivOfIso
        ((freeModuleSheafPullbackIso t.left (rank s)).symm ≪≫
          (Scheme.Modules.pullback t.left).mapIso ((basedRealizationPullback P rank E B.hom).basis s) ≪≫
            moduleOverComparison t (E.realization.obj.carrier s)).symm
        ((moduleOverComparison t (E.realization.obj.carrier s)).symm ≪≫
          (Scheme.Modules.pullback t.left).mapIso (realizationAutCarriersHom P rank E.realization B.hom a s) ≪≫
            moduleOverComparison t (E.realization.obj.carrier s)) :=
      congrArg₂ (fun (d : Marked.freeModuleSheaf A.left (rank s) ≅ M) (z : Aut M) =>
        Aut.autMulEquivOfIso d.symm z) hb ha
    _ = (freeModuleSheafPullbackIso t.left (rank s)).symm ≪≫
        (Scheme.Modules.pullback t.left).mapIso
          (Aut.autMulEquivOfIso ((basedRealizationPullback P rank E B.hom).basis s).symm
            (realizationAutCarriersHom P rank E.realization B.hom a s)) ≪≫
          freeModuleSheafPullbackIso t.left (rank s) :=
      conjugation_transport (Scheme.Modules.pullback t.left)
        (freeModuleSheafPullbackIso t.left (rank s)).symm
        (moduleOverComparison t (E.realization.obj.carrier s))
        ((basedRealizationPullback P rank E B.hom).basis s)
        (realizationAutCarriersHom P rank E.realization B.hom a s)
    _ = _ :=
      congrArg (freeSheafAutomorphismPullback t.left (rank s))
        (basedAutFreeHom_apply P rank E B a s).symm


omit [Finite sig.SortType] in
/-- The native matrix family reads each original free-carrier conjugation. -/
private theorem basedAutMatrixHom_apply (E : Marked.SchemeBasedRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E.realization)) (s) :
    basedAutMatrixHom P rank E A a s =
      freeSheafAutomorphismEquiv A.left (rank s) (basedAutFreeHom P rank E A a s) := rfl

/-- The original native frame-group points of conjugated automorphisms are natural in every slice test. -/
theorem basedAutFrameGroupHom_natural (E : Marked.SchemeBasedRealization P rank b)
    {A B : Over T} (t : A ⟶ B)
    (a : Aut ((schemeRealizationPullback P rank b B.hom).obj E.realization)) :
    basedAutFrameGroupHom P rank E A (pullRealizationIsoOver P rank E.realization E.realization t a) =
      (Over.map b).map t ≫ basedAutFrameGroupHom P rank E B a := by
  apply (frameGroupPoints rank ((Over.map b).obj A)).injective
  funext s
  rw [frameGroupPoints_natural, basedAutFrameGroupHom_points, basedAutFrameGroupHom_points,
    basedAutMatrixHom_apply, basedAutMatrixHom_apply, basedAutFreeHom_pull]
  exact freeSheafAutomorphismEquiv_natural t.left (rank s) (basedAutFreeHom P rank E B a s)

/-- Actual chosen-frame conjugation is a natural homomorphism of the original automorphism and stabilizer functors. -/
def basedAutStabilizerNat (E : Marked.SchemeBasedRealization P rank b) :
    representedAutomorphismFunctor P rank E.realization ⟶
      genericStabilizerFunctor (basedAction P rank) b (basedPoint P rank E) where
  app A := GrpCat.ofHom (basedAutStabilizerHom P rank E A.unop)
  naturality {A B} f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    exact basedAutFrameGroupHom_natural P rank E f.unop a

/-- Objectwise bijective natural group homomorphisms give a natural group isomorphism, abstractly. -/
private def groupNatIsoOfBijective {C : Type*} [Category C] (F H : C ⥤ GrpCat) (n : F ⟶ H)
    (hn : ∀ A, Function.Bijective (n.app A).hom) : F ≅ H :=
  NatIso.ofComponents (fun A => MulEquiv.toGrpIso (MulEquiv.ofBijective (n.app A).hom (hn A)))
    (fun {A B} f => by
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro a
      exact congrArg (fun m : F.obj A ⟶ H.obj B => m.hom a) (n.naturality f))

/-- Actual chosen-frame conjugation is an isomorphism of the original group-valued test functors. -/
def basedAutStabilizerNatIso (E : Marked.SchemeBasedRealization P rank b) :
    representedAutomorphismFunctor P rank E.realization ≅
      genericStabilizerFunctor (basedAction P rank) b (basedPoint P rank E) :=
  groupNatIsoOfBijective _ _ (basedAutStabilizerNat P rank E)
    (fun A => ⟨basedAutStabilizerHom_injective P rank E A.unop,
      basedAutStabilizerHom_surjective P rank E A.unop⟩)


/-- Isomorphic represented group functors give an actual isomorphism of their native representing group objects. -/
@[irreducible] private def groupIsoOfRepresentations {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X Y : C) (F H : Cᵒᵖ ⥤ GrpCat) (r : (F ⋙ forget _).RepresentableBy X)
    (q : (H ⋙ forget _).RepresentableBy Y) (e : F ≅ H) :
    letI := GrpObj.ofRepresentableBy X F r
    letI := GrpObj.ofRepresentableBy Y H q
    (Grp.mk X : Grp C) ≅ Grp.mk Y := by
  letI := GrpObj.ofRepresentableBy X F r
  letI := GrpObj.ofRepresentableBy Y H q
  let e' : yonedaGrp.obj (Grp.mk X : Grp C) ≅ yonedaGrp.obj (Grp.mk Y : Grp C) :=
    yonedaGrpObjIsoOfRepresentableBy X F r ≪≫ e ≪≫ (yonedaGrpObjIsoOfRepresentableBy Y H q).symm
  exact yonedaGrpFullyFaithful.preimageIso e'

/-- Section 6.4's chosen basis identifies the actual automorphism group scheme with the actual coefficient stabilizer. -/
def basedAutomorphismStabilizerIso (E : Marked.SchemeBasedRealization P rank b) :
    representedAutomorphismGroup P rank E.realization ≅
      genericStabilizerGroup (basedAction P rank) b (basedPoint P rank E) :=
  groupIsoOfRepresentations _ _ _ _ (representedAutomorphismRepresentation P rank E.realization)
    (genericStabilizerRepresentation (basedAction P rank) b (basedPoint P rank E))
    (basedAutStabilizerNatIso P rank E)

/-- An actual frame of the identity pullback gives the original realization its chosen actual global bases. -/
def realizationBasedOfFrame (E : SchemeRealization P rank b) (frame : Frames P rank E (𝟙 T)) :
    Marked.SchemeBasedRealization P rank b :=
  ⟨E, fun s => frame s ≪≫ (Scheme.Modules.pullbackId T).app (E.obj.carrier s)⟩

/-- The precise frame form of Section 6.4's automorphism-stabilizer group-scheme isomorphism. -/
def framedAutomorphismStabilizerIso (E : SchemeRealization P rank b) (frame : Frames P rank E (𝟙 T)) :
    representedAutomorphismGroup P rank E ≅
      genericStabilizerGroup (basedAction P rank) b
        (basedPoint P rank (realizationBasedOfFrame P rank E frame)) :=
  basedAutomorphismStabilizerIso P rank (realizationBasedOfFrame P rank E frame)

section NativePullbackComparison
omit [Finite sig.SortType]

/-- Transporting an automorphism through two isomorphisms agrees with the two successive
 conjugations. -/
private theorem isoConjugate_composite {C : Type*} [Category C] {A B D : C}
    (c : A ≅ B) (e : B ≅ D) (a : A ≅ A) :
    (c ≪≫ e).symm ≪≫ a ≪≫ (c ≪≫ e) =
      e.symm ≪≫ (c.symm ≪≫ a ≪≫ c) ≪≫ e := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]

/-- A natural isomorphism identifies the two functorial images of an automorphism by conjugation. -/
private theorem isoConjugate_natural {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (c : F ≅ G) (X : C) (a : X ≅ X) :
    (c.app X).symm ≪≫ F.mapIso a ≪≫ c.app X = G.mapIso a := by
  apply Iso.ext
  change c.inv.app X ≫ F.map a.hom ≫ c.hom.app X = G.map a.hom
  rw [c.hom.naturality, ← Category.assoc, c.inv_hom_id_app, Category.id_comp]

/-- Applying two functors to an isomorphism agrees with applying their composite. -/
private theorem functorComposite_mapIso {C D H : Type*}
    [Category C] [Category D] [Category H] (F : C ⥤ D) (G : D ⥤ H)
    {X Y : C} (a : X ≅ Y) : G.mapIso (F.mapIso a) = (F ⋙ G).mapIso a := by
  apply Iso.ext
  rfl

/-- Forgetting the realization predicates exposes the coefficient-base transport followed by the
 canonical comparison of pulled-back structures. -/
private theorem nativePullbackComp_raw (E : SchemeRealization P rank b)
    {U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U) :
    (schemeRealizationProperty P rank ((g ≫ f) ≫ b)).ι.mapIso
      ((schemeRealizationPullbackComp P rank b f g).app E) =
    (schemeRealizationBaseMapCongrForgetIso P rank (Category.assoc g f b).symm).app
      ((schemeRealizationPullback P rank (f ≫ b) g).obj
        ((schemeRealizationPullback P rank b f).obj E)) ≪≫
      pullStructureCompIso f g E.obj (fun s => (E.property.1 s).1) := by
  apply Iso.ext
  rfl

/-- Forgetting after pulling back a realization isomorphism gives the pullback of its underlying
 structure isomorphism. -/
private theorem nativePullbackIso_raw {U V : Scheme.{u}}
    {c : U ⟶ Spec (CommRingCat.of k)} (g : V ⟶ U)
    {E F : SchemeRealization P rank c} (a : E ≅ F) :
    (schemeRealizationProperty P rank (g ≫ c)).ι.mapIso
      ((schemeRealizationPullback P rank c g).mapIso a) =
      pullStructureIso g (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1)
        ((schemeRealizationProperty P rank c).ι.mapIso a) := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullStructureIso_onSort]
  rfl

/-- The isomorphism pulled along a slice arrow has the underlying structure map supplied by the
 canonical test-scheme pullback. -/
private theorem nativeSlicePullback_raw (E F : SchemeRealization P rank b)
    {U V : Scheme.{u}} {f : U ⟶ T} {f' : V ⟶ T}
    (t : Over.mk f' ⟶ Over.mk f)
    (a : (schemeRealizationPullback P rank b f).obj E ≅
      (schemeRealizationPullback P rank b f).obj F) :
    (schemeRealizationProperty P rank (f' ≫ b)).ι.mapIso
      (pullRealizationIsoOver P rank E F t a) =
    pullStructureTestIso E.obj F.obj (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) t
      ((schemeRealizationProperty P rank (f ≫ b)).ι.mapIso a) := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullStructureTestIso_onSort]
  exact pullRealizationIsoOver_onSort P rank E F t a s

/-- For a triangle given by a composite scheme map, the slice comparison is the original structure-
 pullback composition comparison. -/
private theorem canonicalSliceComp_raw (E : SchemeRealization P rank b)
    {U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U) :
    pullStructureOverIso (Over.mk f) (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f)
      E.obj (fun s => (E.property.1 s).1) =
      pullStructureCompIso f g E.obj (fun s => (E.property.1 s).1) := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullStructureOverIso_onSort]
  rw [show (pullStructureCompIso f g E.obj (fun s => (E.property.1 s).1)).hom.onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s) from
    schemeStructurePullbackComp_onSort f g
      ⟨E.obj, fun s => (E.property.1 s).1.quasiCoherent⟩ s]
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The actual slice pullback agrees with the original realization pullback composition and base-map transport. -/
theorem pullRealizationIsoOver_eq_native (E : SchemeRealization P rank b)
    {U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (a : Aut ((schemeRealizationPullback P rank b f).obj E)) :
    pullRealizationIsoOver P rank E E
      (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f) a =
      let e := (schemeRealizationPullbackComp P rank b f g).app E
      e.symm ≪≫
        (schemeRealizationBaseMapCongr P rank (Category.assoc g f b).symm).functor.mapIso
          ((schemeRealizationPullback P rank (f ≫ b) g).mapIso a) ≪≫ e := by
  apply Iso.ext
  apply (schemeRealizationProperty P rank ((g ≫ f) ≫ b)).fullyFaithfulι.map_injective
  have h : (schemeRealizationProperty P rank ((g ≫ f) ≫ b)).ι.mapIso
      (pullRealizationIsoOver P rank E E (Over.homMk g rfl) a) =
      (schemeRealizationProperty P rank ((g ≫ f) ≫ b)).ι.mapIso
        (((schemeRealizationPullbackComp P rank b f g).app E).symm ≪≫
          (schemeRealizationBaseMapCongr P rank (Category.assoc g f b).symm).functor.mapIso
            ((schemeRealizationPullback P rank (f ≫ b) g).mapIso a) ≪≫
          (schemeRealizationPullbackComp P rank b f g).app E) := by
    rw [nativeSlicePullback_raw]
    simp only [Functor.mapIso_trans, Functor.mapIso_symm]
    rw [nativePullbackComp_raw, isoConjugate_composite]
    rw [functorComposite_mapIso
      (schemeRealizationBaseMapCongr P rank (Category.assoc g f b).symm).functor
      (schemeRealizationProperty P rank ((g ≫ f) ≫ b)).ι]
    rw [isoConjugate_natural
      (schemeRealizationBaseMapCongrForgetIso P rank (Category.assoc g f b).symm)]
    rw [nativePullbackIso_raw]
    unfold pullStructureTestIso
    rw [canonicalSliceComp_raw]
    rfl
  exact congrArg Iso.hom h

end NativePullbackComparison

end
end SHIGURE.RealizationFamilies.Quotient
