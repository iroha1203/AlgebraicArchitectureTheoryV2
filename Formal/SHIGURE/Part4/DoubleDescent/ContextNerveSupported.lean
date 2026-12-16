import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveFields
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveTransport
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueRestricted

/-! # Adding the supported conditions of Setting 10.1 to the context axis

## Implementation notes

The grid needs one predicate on the raw transition category. Combine
the equations and all supported tests there, rather than changing the
overlap categories or adding evidence to the maps. This permits the
other axis to use the same componentwise restriction formulas.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory DeclFields DeclarationContext
universe u v w t r
variable {P : PrimitivePresentation.{u}} {D : Type v} [Category.{w} D]
  {R : Rules.{u,v,w,t} P D} {U : DeclarationContext P} {J : Type r}
  (L : J → Condition R) (K : DeclarationCover U)

/-- The pair equations together with the tests visible in each patch. -/
def supported : ObjectProperty (Raw (presheaf R) (Native.meets P) K.piece) :=
  fun A => valid _ _ _ A ∧ ∀ i, accepts L (K.piece i) (A.obj i)

/-- Isomorphism invariance on raw transitions, including the Law tests. -/
theorem supported_of_iso {A B : Raw (presheaf R) (Native.meets P) K.piece} (e : A ≅ B)
    (h : supported L K A) : supported L K B := by
  refine ⟨transport e h.1, fun i => ?_⟩
  let p := Transition.forget (source (presheaf R) (Native.meets P) K.piece)
    (target (presheaf R) (Native.meets P) K.piece)
  exact accepts_of_iso L (U := K.piece i) (Pi.isoApp (p.mapIso e) i) (h.2 i)

/-- On data of Definition 10.2 only the supported tests remain to check. -/
theorem supported_iff (A : Data (presheaf R) K.piece) :
    supported L K ((encode _ (Native.meets P) _).obj A).obj ↔ acceptsLocally L K A :=
  ⟨fun h => h.2, fun h => ⟨((encode _ (Native.meets P) _).obj A).property, h⟩⟩

/-- Change of presentation on the supported subcategories. -/
def supportedEncode : (acceptsLocally L K).FullSubcategory ⥤ (supported L K).FullSubcategory :=
  TensorLaws.restrict (encode _ (Native.meets P) K.piece ⋙ (valid _ _ _).ι)
    _ _ (fun A => (supported_iff L K A).symm)

/-- The pairwise presentation still describes the entire supported category. -/
theorem supportedEncode_equiv : (supportedEncode L K).IsEquivalence := by
  let G := encode (presheaf R) (Native.meets P) K.piece
  letI : G.IsEquivalence := encode_isEquivalence _ _ _
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro A B f g e
    apply ObjectProperty.hom_ext
    apply G.map_injective
    exact ObjectProperty.hom_ext _ (congrArg (fun k => k.hom) e)
  · intro A B f
    let g : G.obj A.obj ⟶ G.obj B.obj := ObjectProperty.homMk f.hom
    refine ⟨ObjectProperty.homMk (G.preimage g), ObjectProperty.hom_ext _ ?_⟩
    exact congrArg (fun k => k.hom) (G.map_preimage g)
  · intro A
    let X : (valid (presheaf R) (Native.meets P) K.piece).FullSubcategory :=
      ⟨A.obj, A.property.1⟩
    let Y := (pairs X).extend
    have h : G.obj Y = X := encode_obj_extend _ _ _ X
    have k : acceptsLocally L K Y := A.property.2
    refine ⟨⟨Y, k⟩, ⟨ObjectProperty.isoMk _ (eqToIso ?_)⟩⟩
    exact congrArg (fun x => x.obj) h

variable (joint : SupportCover.Together K (fun j => (L j).refs))

/-- The supported chart comparison used by Theorem 10.6. -/
def supportedComparison (joint : SupportCover.Together K (fun j => (L j).refs)) :
    (accepts L U).FullSubcategory ⥤ (supported L K).FullSubcategory :=
  checkedComparison L K joint ⋙ supportedEncode L K

/-- Every local component is the original restriction of the global map. -/
theorem supportedComparison_map {A B : (accepts L U).FullSubcategory} (f : A ⟶ B)
    (i : K.Index) : ((supportedComparison L K joint).map f).hom.app i =
      (DeclFields.res R (K.subset i)).map f.hom := rfl

/-- Joint support and primitive transport recover all data and maps. -/
theorem supportedComparison_equiv (M : Transport R) :
    (supportedComparison L K joint).IsEquivalence := by
  letI := checkedEquivalence L K joint M
  letI := supportedEncode_equiv L K
  change (checkedComparison L K joint ⋙ supportedEncode L K).IsEquivalence
  infer_instance

end SHIGURE.Inclusion.Nerve
