import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGlobal

/-! # Global arrows in Proposition 12.18 for declaration covers -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))

/-- Read a global model isomorphism on every declaration intersection. -/
def view : View (diagram c p) where
  read := fun {x y} A f =>
    (res (inside c A)).core.map (show (x : Core (Models U)) ⟶ y from f)
  id := fun x A => (res (inside c A)).core.map_id x
  comp := fun _ f g => (res (inside c _)).core.map_comp f g
  cut := by
    intro x y A B h f
    apply Core.hom_ext
    exact Inclusion.pull_map (F := modelPresheaf P) (A := (x : Core (Models U)).of)
      (B := (y : Core (Models U)).of) f.iso.hom (inside c A) (smaller c h)

/-- No choice of local identification is involved in restricting a global arrow. -/
theorem view_read (A : Region (patches c)) {x y : Core (Models U)} (f : x ⟶ y) :
    ((view c p).read (x := x) (y := y) A f).iso.hom =
      (res (inside c A)).map f.iso.hom := rfl

end Native

end SHIGURE.Banded.Loop
