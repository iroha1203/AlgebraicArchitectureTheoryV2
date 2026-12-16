import Formal.SHIGURE.Part4.Ariadne.FaithDescent
import Formal.SHIGURE.Part4.Ariadne.FaithPoints
import Formal.SHIGURE.Part4.Ariadne.MovedComparison
import Formal.SHIGURE.Part4.Ariadne.RestrictApplication

/-! # The inclusions of fixed subcategories in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

open FixedShape

/-- The fixed presentation remembers the name of each of its vertices. -/
theorem Closed.index_injective (P : Closed K) : Function.Injective P.index.obj := by
  rintro ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ e
  have eq : x = y := congrArg (fun z : Shape.J K => (z.as : V)) e
  subst y
  rfl

/-- The fixed vertices always form a subcategory in the sense of Definition 8.11. -/
theorem Closed.points_inclusion (P : Closed K) :
    Function.Injective (points P.index).obj ∧ (points P.index).Faithful :=
  ⟨points_injective _ P.index_injective, points_faithful _⟩

/-- The second subcategory keeps all images of fixed arrows, including comparisons. -/
theorem Closed.image_inclusion (P : Closed K) :
    Function.Injective (image P.index).obj ∧ (image P.index).Faithful :=
  ⟨image_injective _ P.index_injective, image_faithful _⟩

/-- Every actual repair forces the needed compatibility of the reference. -/
theorem Repair.compatible (A : Repair H L S) (h : L.P.Fixed H) :
    Compatible L.P.index (L.P.fixedDiagram H h) :=
  compatible_of_completion _ _ ((completeRepair H L S h).obj A)

/-- The same condition follows directly from the transported identification. -/
theorem Moved.compatible (A : Moved H L S) (h : L.P.Fixed H) :
    Compatible L.P.index (L.P.fixedDiagram H h) :=
  compatible_of_completion _ _ (A.completion h)

end SHIGURE.Ariadne
