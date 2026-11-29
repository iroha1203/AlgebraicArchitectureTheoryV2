import Formal.SHIGURE.Part2.Quotient.RealizationFrameFunctor
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Faithfulness of the actual realization frame functor

Theorem 6.7 retains all realization isomorphisms: their actual maps of
frame schemes determine their carrier maps. The simultaneous frame opens
supply a genuine fppf cover, and the existing quasi-coherent module descent
comparison reflects equality after pullback to that cover.

## Implementation notes
The first comparisons use abstract frames, before specializing to the
selected simultaneous frame cover. This keeps concrete sheaf pullback data
out of equality matching. All-base core arrows are then normalized to
fixed-base realization isomorphisms and read through the original frame
functor's public native-map comparison.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- Equality of native frame maps gives equality of actual postcomposition
on any chosen frame on any test scheme. -/
private theorem mapFrames_eq_of_frameSchemeHom_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (e d : E ≅ F)
    (h : (frameSchemeIsoOfRealizationIso P rank e).hom =
      (frameSchemeIsoOfRealizationIso P rank d).hom)
    (U : Over T) (a : Frames P rank E U.hom) :
    mapFrames P rank e U.hom a = mapFrames P rank d U.hom a := by
  let x := (framePointOverEquiv P rank E U).symm a
  have hx := congrArg (fun q => x ≫ q) h
  have hs := congrArg (framePointOverEquiv P rank F U) hx
  rw [frameSchemeIsoOfRealizationIso_points,
    frameSchemeIsoOfRealizationIso_points] at hs
  simpa only [x, Equiv.apply_symm_apply] using hs

omit [Finite sig.SortType] in
/-- A genuine basis cancels from equality of actual transported frames,
recovering equality of the pulled-back carrier morphisms. -/
private theorem pullback_carrier_eq_of_mapFrames_eq {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (e d : E ≅ F) (f : U ⟶ T) (a : Frames P rank E f)
    (h : mapFrames P rank e f a = mapFrames P rank d f a) (s : sig.SortType) :
    (Scheme.Modules.pullback f).map (e.hom.hom.onSort s) =
      (Scheme.Modules.pullback f).map (d.hom.hom.onSort s) := by
  have hs := congrArg (fun z => (z s).hom) h
  change (a s).hom ≫ (Scheme.Modules.pullback f).map (e.hom.hom.onSort s) =
    (a s).hom ≫ (Scheme.Modules.pullback f).map (d.hom.hom.onSort s) at hs
  exact (cancel_epi (a s).hom).mp hs

/-- The actual frame-scheme map determines a fixed-base realization
isomorphism. Carrier equality is reflected by the genuine fppf frame cover. -/
theorem frameSchemeIsoOfRealizationIso_hom_injective {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b} :
    Function.Injective (fun e : E ≅ F => (frameSchemeIsoOfRealizationIso P rank e).hom) := by
  intro e d h
  let C := frameTrivializingCover P rank E
  let D : FppfCover.{u,u} T := C.changeProp (Q := FppfComponent)
    (fun j => ⟨inferInstance, inferInstance⟩)
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  apply quasiCoherentMap_eq_of_fppf D (E.property.1 s).1.quasiCoherent
    (F.property.1 s).1.quasiCoherent
  intro j
  let a : Frames P rank E (D.f j) := frameTrivialization P rank E j
  exact pullback_carrier_eq_of_mapFrames_eq P rank e d (D.f j) a
    (mapFrames_eq_of_frameSchemeHom_eq P rank e d h (Over.mk (D.f j)) a) s

/-- Equality of actual quotient maps on fixed-base core arrows gives
native frame-map equality through the original public heterogeneous comparison. -/
private theorem realizationIso_eq_of_frameFunctor_map_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (e d : E ≅ F)
    (h : (realizationFrameFunctor P rank T).map (realizationCoreHom P rank e) =
      (realizationFrameFunctor P rank T).map (realizationCoreHom P rank d)) : e = d := by
  apply frameSchemeIsoOfRealizationIso_hom_injective P rank
  apply Over.OverMorphism.ext
  have hm := congr_arg_heq
    (fun m : (realizationFrameFunctor P rank T).obj (realizationCoreObject P rank E) ⟶
      (realizationFrameFunctor P rank T).obj (realizationCoreObject P rank F) =>
        m.iso.iso.hom.left) h
  exact eq_of_heq ((realizationFrameFunctor_map_core_hom_heq P rank e).symm.trans
    (hm.trans (realizationFrameFunctor_map_core_hom_heq P rank d)))

/-- The actual realization-to-quotient frame functor is faithful on
all test schemes and all original coefficient-base maps. -/
instance realizationFrameFunctor_faithful (T : Scheme.{u}) :
    (realizationFrameFunctor P rank T).Faithful where
  map_injective := by
    intro X Y e d h
    rcases X with ⟨⟨⟨⟨b⟩, A⟩, hA⟩⟩
    rcases Y with ⟨⟨⟨⟨c⟩, B⟩, hB⟩⟩
    have hb : b = c := Discrete.eq_of_hom e.iso.hom.hom.1
    subst c
    let E0 : SchemeRealization P rank b := ⟨A, hA⟩
    let F0 : SchemeRealization P rank b := ⟨B, hB⟩
    let i : E0 ≅ F0 := ObjectProperty.isoMk _ {
      hom := e.iso.hom.hom.2
      inv := e.iso.inv.hom.2
      hom_inv_id := congrArg (fun m => m.hom.2) e.iso.hom_inv_id
      inv_hom_id := congrArg (fun m => m.hom.2) e.iso.inv_hom_id }
    let j : E0 ≅ F0 := ObjectProperty.isoMk _ {
      hom := d.iso.hom.hom.2
      inv := d.iso.inv.hom.2
      hom_inv_id := congrArg (fun m => m.hom.2) d.iso.hom_inv_id
      inv_hom_id := congrArg (fun m => m.hom.2) d.iso.inv_hom_id }
    have he : e = realizationCoreHom P rank i := by
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · rfl
    have hd : d = realizationCoreHom P rank j := by
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · rfl
    rw [he, hd] at h
    have hij : i = j := realizationIso_eq_of_frameFunctor_map_eq P rank i j h
    rw [he, hd, hij]

end
end SHIGURE.RealizationFamilies.Quotient
