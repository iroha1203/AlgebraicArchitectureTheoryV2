import Formal.SHIGURE.Part4.DoubleDescent.GridCopyData
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareDeclaration

/-! # Finite and infinite labels on the two contexts of Example 10.5 -/

noncomputable section
namespace SHIGURE.SheafGrid.CopyExample
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge FiniteCopy MixedSquare.Example
variable {S : Scheme.{0}} (C : Scheme.OpenCover.{0} S)

/-- Every visible sort has the same set of labels. -/
def copied (X : Type) : Model (theory (union context)) :=
  ⟨⟨fun _ => X, (fun p => nomatch p.val), (fun p => nomatch p.val),
    (fun p => nomatch p.val), (fun p => nomatch p.val), (fun p => nomatch p.val)⟩,
    fun l => nomatch l.val⟩

/-- The common sort and the two private sorts exhaust this declaration context. -/
private theorem finite_declarations : Finite (union context).Retained := by
  let f : Bool × Bool → (union context).Retained := fun z =>
    if z.2 then ⟨.sort (some z.1), z.1, Or.inr rfl⟩ else ⟨.sort none, z.1, Or.inl rfl⟩
  apply Finite.of_surjective f
  rintro ⟨d,i,h⟩
  rcases h with rfl | rfl
  · exact ⟨(i,false), rfl⟩
  · exact ⟨(i,true), rfl⟩

/-- The same two contexts and coefficient cover accept two labels
and rule out infinitely many labels on any nonempty base. -/
theorem contrast (x : S) :
    let F := (coeffStage C declarationCover).restrict
    localSplit C declarationCover (F.obj (constantStructure S (copied Bool).obj)) ∧
    ¬ localSplit C declarationCover (F.obj (constantStructure S (copied ℕ).obj)) := by
  letI := finite_declarations
  refine ⟨(split_detect C declarationCover _).mp
    (constant _ S (copied Bool) (fun _ => inferInstanceAs (Finite Bool))), fun h => ?_⟩
  exact @not_finite ℕ inferInstance (finite_at _ x (copied ℕ)
    ((split_detect C declarationCover _).mpr h) ⟨none,false,shared false⟩)

end SHIGURE.SheafGrid.CopyExample
