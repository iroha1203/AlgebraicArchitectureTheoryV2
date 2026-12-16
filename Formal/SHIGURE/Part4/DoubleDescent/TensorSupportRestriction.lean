import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportWritten

/-! # Restricting tensor models and their structure maps to a closed context

## Implementation notes

An arbitrary quasi-inverse of the field equivalence recovers a model
only up to isomorphism. Fixing the object map to `reduct h` with
`copyObj` and `Functor.Faithful.div` keeps the original sort carriers
definitionally unchanged. This lets `restriction_map` compare the
underlying linear maps directly.
-/

noncomputable section
namespace SHIGURE.TensorSupport
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

/-- Rebuild the ambient tensor copies on retained declarations. Conjugate
the restricted field maps by the identifications of the rebuilt fields,
then lift them along the fully faithful comparison. -/
def restriction (S : Scheme.{u}) (h : V ≤ U) : Whole S U ⥤ Whole S V :=
  letI := fields_isEquivalence S V
  let F := (fields S U ⋙ res (rules S P) h).copyObj
    (fun X => (fields S V).obj (reduct h X))
    (fun X => (eqToIso (decompose_realize ((res (rules S P) h).obj (decompose X)))).symm)
  Functor.Faithful.div F (fields S V) (reduct h) (fun _ => rfl)
    (fun {X Y} f => (fields S V).preimage (X := reduct h X) (Y := reduct h Y) (F.map f))
    (by
      intro X Y f
      exact heq_of_eq ((fields S V).map_preimage (X := reduct h X) (Y := reduct h Y) (F.map f)))

/-- Decomposition commutes with declaration restriction on objects and all arrows. -/
theorem restriction_fields (S : Scheme.{u}) (h : V ≤ U) :
    restriction S h ⋙ fields S V = fields S U ⋙ res (rules S P) h := by
  letI := fields_isEquivalence S V
  refine CategoryTheory.Functor.ext (fun X => decompose_realize ((res (rules S P) h).obj (decompose X))) ?_
  intro X Y f
  exact (fields S V).map_preimage (X := reduct h X) (Y := reduct h Y) _

/-- The natural comparison with the restriction used in declaration descent. -/
def restrictionIso (S : Scheme.{u}) (h : V ≤ U) :
    restriction S h ⋙ fields S V ≅ fields S U ⋙ res (rules S P) h :=
  eqToIso (restriction_fields S h)

/-- Each retained original sort carries precisely the original linear map. -/
theorem restriction_map (h : V ≤ U) {X Y : Whole S U} (f : X ⟶ Y) (s : SortName V) :
    ((restriction S h).map f).hom.hom.onSort (Sum.inl s) =
      f.hom.hom.onSort (Sum.inl (SheafBridge.includeSort h s)) := by
  let π : LocalData S V ⥤ S.Modules :=
    atSort (R := rules S P) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsQuasiCoherentModule)
  have e := congrArg (fun F : Whole S U ⥤ LocalData S V => F ⋙ π) (restriction_fields S h)
  exact eq_of_heq (Functor.hcongr_hom e f)

end SHIGURE.TensorSupport
