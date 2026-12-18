import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeMeet
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeView
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDescent
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEffective

/-! # Matching arrows on the double overlaps of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))
  {x y : Core (Models U)} (b : View.Pieces (diagram c p) x y)
  (h : View.Match (D := diagram c p) (x := x) (y := y) b)
open Inclusion.Native

include h in
/-- Matching over a double intersection gives precisely the naturality
square for the two native descent data of Definition 10.2. -/
theorem matched (i j : c.Index) :
    (((comparison c).obj x.of).iso i j (inter_le_left _ _) (inter_le_right _ _)).hom ≫
      (res (inter_le_left (c.piece i) (c.piece j))).map (b i).iso.hom =
    (res (inter_le_right (c.piece i) (c.piece j))).map (b j).iso.hom ≫
      (((comparison c).obj y.of).iso i j (inter_le_left _ _) (inter_le_right _ _)).hom := by
  let a := inter_le_left (c.piece i) (c.piece j)
  let d := inter_le_right (c.piece i) (c.piece j)
  have e := congrArg (fun f => f.iso.hom) (h (double c i j) i j (left c i j) (right c i j))
  change Inclusion.pull (modelPresheaf P) (h := c.subset i) (k := c.subset i)
      (A := x.of) (B := y.of) (b i).iso.hom a =
    Inclusion.pull (modelPresheaf P) (h := c.subset j) (k := c.subset j)
      (A := x.of) (B := y.of) (b j).iso.hom d at e
  have w := congrArg (fun f => eqToHom (x.of.restrict_comp (c.subset j) d) ≫ f ≫
    eqToHom (y.of.restrict_comp (c.subset i) a).symm) e
  simp only [pull_eq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.comp_id, Category.id_comp] at w
  exact w

end Native

end SHIGURE.Banded.Loop
