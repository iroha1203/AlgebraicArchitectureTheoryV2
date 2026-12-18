import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleData

/-! # The full subcategory can be proper in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test
open SHIGURE.Banded.Test

/-- The discrete groupoid with two possible local labels. -/
def labels : Groupoid.{0} Bool where
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

/-- The prescribed label is true on every patch. -/
def labeled : Diagram.{0,0,0,0,0} repeated where
  G := Bool
  Obj _ := Bool
  cat _ := labels
  obj a := a.val.elim (fun _ => true) id
  cut := fun {_ _} _ {_ _} f => f
  cut_id _ _ := rfl
  cut_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  cut_self _ := rfl
  cut_cut := fun {_ _ _} _ _ {_ _} _ => rfl

local instance : Groupoid labeled.G := labels

/-- One global object survives and the other is excluded. -/
theorem proper : locally labeled true ∧ ¬ locally labeled false := by
  refine ⟨⟨fun _ => 𝟙 _⟩,?_⟩
  rintro ⟨e⟩
  exact Bool.false_ne_true (show PLift (false = true) from e 0).down

end Test

end SHIGURE.Banded.Loop
