import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralOrder
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFixed

/-! # The comparison (13.1) on the original category -/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Category.{z} c.Index]

variable [IsFiltered c.Index] (h : Inclusions c)

/-- Universal among cones on the original model diagram. -/
def universal : Limits.IsLimit (canonical h) := by
  letI := reach c.Index
  exact
    { lift := fun s => (limit (directed h)).lift (ordered h s)
      fac := fun s i => (limit (directed h)).fac (ordered h s) i
      uniq := fun s m e => (limit (directed h)).uniq (ordered h s) m e }

/-- The comparison for any chosen strict inverse limit. -/
def iso {s : Limits.Cone (models h)} (p : Limits.IsLimit s) :
    Cat.of (Native U) ≅ s.pt :=
  (universal h).conePointUniqueUpToIso p

/-- The components of the comparison remain the actual restrictions. -/
theorem iso_at {s : Limits.Cone (models h)} (p : Limits.IsLimit s) (i : c.Index) :
    (iso h p).hom ≫ s.π.app (op i) =
      (Selected.modelRestriction (c.subset i)).toCatHom :=
  (universal h).conePointUniqueUpToIso_hom_comp p (op i)

end SHIGURE.Fragments.General
