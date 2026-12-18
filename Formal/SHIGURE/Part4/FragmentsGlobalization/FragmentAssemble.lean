import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentLegs

/-! # From compatible cone legs to matching objects and maps in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} (s : Limits.Cone (diagram h))

/-- Each object in the source category gives a matching family. -/
def family (A : s.pt) : OrdinaryMatch c.piece where
  pieceModel i := (leg s i).obj A
  overlap_eq i j := Functor.congr_obj (component_eq s i j
    (overlapLeft c.piece i j) (overlapRight c.piece i j)) A

/-- Include all arrows of the source category. -/
def assemble : s.pt ⥤ OrdinaryMatch c.piece where
  obj := family s
  map {A B} f :=
    { pieceMap := fun i => (leg s i).map f
      overlap_comm := fun i j => by
        have e := component_eq s i j (overlapLeft c.piece i j) (overlapRight c.piece i j)
        have he := Functor.congr_hom e f
        rw [Functor.comp_map, Functor.comp_map] at he
        rw [he]
        simp }
  map_id A := OrdinaryMatch.Hom.ext fun i => (leg s i).map_id A
  map_comp f g := OrdinaryMatch.Hom.ext fun i => (leg s i).map_comp f g

/-- The component at any stage is exactly the given leg. -/
theorem assemble_project (i : c.Index) :
    assemble s ⋙ OrdinaryMatch.project i = leg s i := rfl

end SHIGURE.Fragments
