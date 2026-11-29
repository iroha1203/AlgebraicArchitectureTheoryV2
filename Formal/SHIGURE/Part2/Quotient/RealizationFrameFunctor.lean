import Formal.SHIGURE.Part2.Quotient.FrameTorsorMorphisms

/-! # The frame functor on realization fibers

Actual realization isomorphisms act on every carrier frame by postcomposition.
The resulting native torsor isomorphisms preserve the primitive coefficient map.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The quotient object constructed from E uses exactly its frame torsor
and its actual primitive-coefficient map. -/
@[irreducible] def quotientObjectOfRealization {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : QuotientObject (basedAction P rank) T where
  base := b
  torsor := frameTorsor P rank E
  map := frameCoefficientMap P rank E
  equivariant := frameCoefficientMap_equivariant P rank E

/-- The actual frame construction, exposed once as its full quotient-object data. -/
theorem quotientObjectOfRealization_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    quotientObjectOfRealization P rank E =
      ⟨b, frameTorsor P rank E, frameCoefficientMap P rank E,
        frameCoefficientMap_equivariant P rank E⟩ := by
  unfold quotientObjectOfRealization
  rfl

/-- The frame construction keeps the original coefficient-base map. -/
theorem quotientObjectOfRealization_base {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (quotientObjectOfRealization P rank E).base = b := by
  unfold quotientObjectOfRealization
  rfl

/-- Its total space over the original coefficient spectrum is the actual frame torsor. -/
theorem quotientObjectOfRealization_totalOverBase {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (quotientObjectOfRealization P rank E).torsor.totalOverBase =
      (frameTorsor P rank E).totalOverBase := by
  unfold quotientObjectOfRealization
  rfl

/-- The dependent torsor field is the original actual frame torsor. -/
theorem quotientObjectOfRealization_torsor {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    HEq (quotientObjectOfRealization P rank E).torsor (frameTorsor P rank E) := by
  unfold quotientObjectOfRealization
  rfl

/-- The map field, on its identified actual domain, is the primitive coefficient map. -/
theorem quotientObjectOfRealization_map {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    eqToHom (quotientObjectOfRealization_totalOverBase P rank E).symm ≫
      (quotientObjectOfRealization P rank E).map = frameCoefficientMap P rank E := by
  unfold quotientObjectOfRealization
  simp only [eqToHom_refl, Category.id_comp]

/-- The frame construction on a native fixed-base realization isomorphism. -/
private def quotientHomOfFixedRealizationIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b} (e : E ≅ F) :
    quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F := by
  unfold quotientObjectOfRealization
  let ti := frameTorsorIsoOfRealizationIso P rank e
  refine { base_eq := rfl, iso := ?_, overTest := ?_, preservesMap := ?_ }
  · unfold RightTorsor.actionOverBase
    exact EquivariantIso.overOriginalBase b (frameGroup rank) ti
  · exact Over.w ti.iso.hom
  · exact frameTorsorIsoOfRealizationIso_coefficient P rank e

/-- The frame construction on a structure isomorphism with its actual base equality. -/
private def quotientHomOfRealizationIso {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (F : SchemeRealization P rank c)
    (hb : b = c) (e : E.obj ≅ F.obj) :
    (quotientObjectOfRealization P rank E) ⟶
      (quotientObjectOfRealization P rank F) := by
  subst c
  exact quotientHomOfFixedRealizationIso P rank (ObjectProperty.isoMk _ e)

/-- The quotient arrow associated to an identity realization is the identity. -/
private theorem quotientHomOfRealizationIso_id {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    quotientHomOfRealizationIso P rank E E rfl (Iso.refl E.obj) = 𝟙 (quotientObjectOfRealization P rank E) := by
  apply QuotientObject.Hom.ext
  apply Iso.ext
  unfold quotientObjectOfRealization
  change (Over.map b).map
    (frameSchemeIsoOfRealizationIso P rank (Iso.refl E)).hom = 𝟙 _
  rw [frameSchemeIsoOfRealizationIso_id, CategoryTheory.Functor.map_id]

/-- The quotient-arrow construction preserves composition of realization isomorphisms. -/
private theorem quotientHomOfRealizationIso_comp {T : Scheme.{u}}
    {b c d : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (F : SchemeRealization P rank c)
    (H : SchemeRealization P rank d) (hb : b = c) (hc : c = d)
    (e : E.obj ≅ F.obj) (f : F.obj ≅ H.obj) :
    quotientHomOfRealizationIso P rank E H (hb.trans hc) (e ≪≫ f) =
      quotientHomOfRealizationIso P rank E F hb e ≫
        quotientHomOfRealizationIso P rank F H hc f := by
  subst c
  subst d
  apply QuotientObject.Hom.ext
  apply Iso.ext
  unfold quotientObjectOfRealization
  change (Over.map b).map
    (frameSchemeIsoOfRealizationIso P rank
      ((ObjectProperty.isoMk _ e : E ≅ F) ≪≫ ObjectProperty.isoMk _ f)).hom = _
  rw [frameSchemeIsoOfRealizationIso_comp, Functor.map_comp]
  rfl

/-- Extract the actual primitive-structure isomorphism from the all-base core. -/
private def allSchemeStructureIso {T : Scheme.{u}}
    {x y : Core (allSchemeRealizations P rank T)} (f : x ⟶ y) :
    x.of.obj.2 ≅ y.of.obj.2 where
  hom := f.iso.hom.hom.2
  inv := f.iso.inv.hom.2
  hom_inv_id := congrArg (fun m : x.of ⟶ x.of => m.hom.2) f.iso.hom_inv_id
  inv_hom_id := congrArg (fun m : y.of ⟶ y.of => m.hom.2) f.iso.inv_hom_id

/-- The actual frame torsor construction is a functor on every test fiber. -/
def realizationFrameFunctor (T : Scheme.{u}) :
    Core (allSchemeRealizations P rank T) ⥤ QuotientObject (basedAction P rank) T where
  obj x := quotientObjectOfRealization P rank ⟨x.of.obj.2, x.of.property⟩
  map f := quotientHomOfRealizationIso P rank
    ⟨_, _⟩ ⟨_, _⟩ (Discrete.eq_of_hom f.iso.hom.hom.1)
    (allSchemeStructureIso P rank f)
  map_id x := quotientHomOfRealizationIso_id P rank ⟨_, _⟩
  map_comp {x y z} f g := by
    have hi : allSchemeStructureIso P rank (f ≫ g) =
        allSchemeStructureIso P rank f ≪≫ allSchemeStructureIso P rank g := by
      apply Iso.ext
      rfl
    rw [hi]
    exact quotientHomOfRealizationIso_comp P rank
      ⟨x.of.obj.2, x.of.property⟩ ⟨y.of.obj.2, y.of.property⟩ ⟨z.of.obj.2, z.of.property⟩
      (Discrete.eq_of_hom f.iso.hom.hom.1) (Discrete.eq_of_hom g.iso.hom.hom.1)
      (allSchemeStructureIso P rank f) (allSchemeStructureIso P rank g)

/-- A fixed-base realization is an object of the actual all-base core. -/
def realizationCoreObject {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Core (allSchemeRealizations P rank T) :=
  ⟨⟨(Discrete.mk b, E.obj), E.property⟩⟩

/-- A fixed-base realization isomorphism retains its original carrier maps in the core. -/
def realizationCoreHom {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) :
    realizationCoreObject P rank E ⟶ realizationCoreObject P rank F :=
  ⟨ObjectProperty.isoMk _ (Iso.prod (Iso.refl (Discrete.mk b))
    ((ObjectProperty.ι (schemeRealizationProperty P rank b)).mapIso e))⟩

omit [Finite sig.SortType] in
/-- All-base pullback and fixed-base pullback give the same actual core object. -/
theorem realizationCoreObject_pullback {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (allSchemeRealizationPullback P rank f).core.obj (realizationCoreObject P rank E) =
      realizationCoreObject P rank ((schemeRealizationPullback P rank b f).obj E) := rfl

omit [Finite sig.SortType] in
/-- The two actual pullback constructions also agree on the native carrier isomorphisms. -/
theorem realizationCoreHom_pullback {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (e : E ≅ F) (f : U ⟶ T) :
    (allSchemeRealizationPullback P rank f).core.map (realizationCoreHom P rank e) =
      realizationCoreHom P rank ((schemeRealizationPullback P rank b f).mapIso e) := rfl

/-- Reading the object field does not unfold the frame functor's map proofs. -/
theorem realizationFrameFunctor_obj (T : Scheme.{u}) (E : Core (allSchemeRealizations P rank T)) :
    (realizationFrameFunctor P rank T).obj E =
      quotientObjectOfRealization P rank ⟨E.of.obj.2, E.of.property⟩ := rfl

/-- On fixed-base objects the forward object map is precisely its named frame construction. -/
theorem realizationFrameFunctor_obj_core {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (realizationFrameFunctor P rank T).obj (realizationCoreObject P rank E) =
      quotientObjectOfRealization P rank E := rfl

/-- Read the original scheme morphism of the fixed-base quotient arrow. -/
private theorem quotientHomOfFixedRealizationIso_scheme_heq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b} (e : E ≅ F) :
    HEq (quotientHomOfFixedRealizationIso P rank e).iso.iso.hom.left
      (frameSchemeIsoOfRealizationIso P rank e).hom.left := by
  unfold quotientObjectOfRealization
  rfl

/-- The quotient-arrow construction agrees with its fixed-base specialization. -/
private theorem quotientHomOfRealizationIso_fixed_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b} (e : E ≅ F) :
    quotientHomOfRealizationIso P rank E F rfl
      ((ObjectProperty.ι (schemeRealizationProperty P rank b)).mapIso e) =
      quotientHomOfFixedRealizationIso P rank e := by
  change quotientHomOfFixedRealizationIso P rank
    (ObjectProperty.isoMk _ ((ObjectProperty.ι (schemeRealizationProperty P rank b)).mapIso e)) = _
  apply congrArg (fun i : E ≅ F => quotientHomOfFixedRealizationIso P rank i)
  apply Iso.ext
  rfl

/-- Read the original scheme morphism of a quotient arrow after base transport. -/
private theorem quotientHomOfRealizationIso_scheme_heq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b} (e : E ≅ F) :
    HEq (quotientHomOfRealizationIso P rank E F rfl
      ((ObjectProperty.ι (schemeRealizationProperty P rank b)).mapIso e)).iso.iso.hom.left
      (frameSchemeIsoOfRealizationIso P rank e).hom.left := by
  have h := quotientHomOfFixedRealizationIso_scheme_heq P rank (T := T) (b := b) (E := E) (F := F) e
  have hm := congr_arg_heq
    (fun m : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F =>
      m.iso.iso.hom.left) (quotientHomOfRealizationIso_fixed_eq P rank e)
  exact hm.trans h

/-- Project the whole map before inspecting its dependent torsor fields. -/
private theorem realizationFrameFunctor_map_core_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b} (e : E ≅ F) :
    (realizationFrameFunctor P rank T).map (realizationCoreHom P rank e) =
      quotientHomOfRealizationIso P rank E F rfl
        ((ObjectProperty.ι (schemeRealizationProperty P rank b)).mapIso e) := rfl

/-- The actual native scheme map on a fixed-base core arrow is its frame-scheme isomorphism. -/
theorem realizationFrameFunctor_map_core_hom_heq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b} (e : E ≅ F) :
    HEq ((realizationFrameFunctor P rank T).map (realizationCoreHom P rank e)).iso.iso.hom.left
      (frameSchemeIsoOfRealizationIso P rank e).hom.left := by
  have h := quotientHomOfRealizationIso_scheme_heq P rank (T := T) (b := b) (E := E) (F := F) e
  have hm := congr_arg_heq
    (fun m : (realizationFrameFunctor P rank T).obj (realizationCoreObject P rank E) ⟶
      (realizationFrameFunctor P rank T).obj (realizationCoreObject P rank F) => m.iso.iso.hom.left)
    (realizationFrameFunctor_map_core_eq P rank e)
  exact hm.trans h

end
end SHIGURE.RealizationFamilies.Quotient
