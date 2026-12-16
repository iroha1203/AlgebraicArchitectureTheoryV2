import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisTests
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareDeclaration

/-! # Testing the original sheaf maps on the two contexts of Example 10.5 -/

noncomputable section
namespace SHIGURE.SheafSupport.AxisExample
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge MixedSquare.Example
variable (S : Scheme.{0})

/-- Place the actual Chapter 4 structures on the two distinct signatures. -/
def charts : (presentation S isolated).Charts declarationCover :=
  fun i => realize (declarationModel S (context i))

/-- A map between the two copies of the labels on every retained sort. -/
def along (z : Bool × Bool) (f : two S ⟶ two S) :
    ((presentation S isolated).source declarationCover).obj (charts S) z ⟶
      ((presentation S isolated).target declarationCover).obj (charts S) z where
  onSort _ := f
  preservesTotal p := nomatch p.val
  preservesRelation p := nomatch p.val
  preservesDomain p := nomatch p.val
  preservesPartial p := nomatch p.val
  preservesQuantity p := nomatch p.val

/-- A reverse map between the two copies of the labels on every retained sort. -/
def back (z : Bool × Bool) (f : two S ⟶ two S) :
    ((presentation S isolated).target declarationCover).obj (charts S) z ⟶
      ((presentation S isolated).source declarationCover).obj (charts S) z where
  onSort _ := f
  preservesTotal p := nomatch p.val
  preservesRelation p := nomatch p.val
  preservesDomain p := nomatch p.val
  preservesPartial p := nomatch p.val
  preservesQuantity p := nomatch p.val

/-- Use the same identification at every pair, including the diagonal. -/
def sample (e : two S ≅ two S) : (presentation S isolated).Raw declarationCover :=
  ⟨charts S, Pi.isoMk fun z =>
    ⟨along S z e.hom, back S z e.inv,
      SheafStructure.Hom.ext (funext fun _ => e.hom_inv_id),
      SheafStructure.Hom.ext (funext fun _ => e.inv_hom_id)⟩⟩

/-- Identity passes, whereas a swap on the diagonal fails at the shared sort. -/
theorem contrast (x : S) :
    (presentation S isolated).valid declarationCover (sample S (Iso.refl _)) ∧
    ¬ (presentation S isolated).valid declarationCover (sample S (swap S)) := by
  rw [valid_iff_edges, valid_iff_edges]
  exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => Category.id_comp (𝟙 (two S))⟩,
    fun h => swap_ne S x (h.1 false none (shared false))⟩

end SHIGURE.SheafSupport.AxisExample
