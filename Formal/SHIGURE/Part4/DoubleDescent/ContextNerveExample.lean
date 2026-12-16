import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveData
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareDeclaration
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIntersections

/-! # The triple equation on the shared sort of Example 10.5

Keep the given declaration cover. The two possible directions on
the overlap are tested separately. Changing just one violates the
triple equation even though both diagonal transitions are identities.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve.Example
open CategoryTheory AlgebraicGeometry MixedSquare.Example
variable (S : Scheme.{0})

/-- The local categories of Chapter 10 on the actual declaration cover. -/
abbrev localModels := DeclFields.presheaf (SheafDecl.rules S isolated)

/-- Only the arrow from the second chart to the first exchanges labels. -/
def broken : Raw (localModels S) (Native.meets isolated) declarationCover.piece :=
  ⟨(declarationData S (Iso.refl _)).obj, Pi.isoMk fun a =>
    let e := if (!(a.1 : Bool) && (a.2 : Bool)) then swap S else Iso.refl _
    ((declarationData S e).pairs (Native.meets isolated)).iso a.1 a.2⟩

/-- Both diagonal tests still pass. -/
theorem self (i : Bool) : (edge (broken S) i i).hom = 𝟙 _ := by
  cases i <;> rfl

/-- Failure of the triple equation is detected at one point of the shared sort. -/
theorem fails (x : S) :
    ¬ valid (localModels S) (Native.meets isolated) declarationCover.piece (broken S) := by
  intro h
  have eq := h.2 false true false
  let V := triple (Native.meets isolated) declarationCover.piece false true false
  have hv : Declaration.sort none ∈ V.declarations :=
    ⟨⟨shared false, shared true⟩, shared false⟩
  have k := congrArg (fun f : declarationModel S V ⟶ declarationModel S V => f.app none hv) eq
  change 𝟙 _ ≫ (swap S).hom = 𝟙 _ at k
  exact swap_ne S x ((Category.id_comp _).symm.trans k)

/-- Specifying the inverse, as in the original example, passes the triple test. -/
theorem passes :
    valid (localModels S) (Native.meets isolated) declarationCover.piece
      (pack ((declarationData S (swap S)).pairs (Native.meets isolated))).obj :=
  (pack ((declarationData S (swap S)).pairs (Native.meets isolated))).property

end SHIGURE.Inclusion.Nerve.Example
