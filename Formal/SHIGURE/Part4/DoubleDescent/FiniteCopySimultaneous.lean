import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyCommon
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyTable
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyCarrier
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyRestriction

/-! # Simultaneous splitting in Section 10.1

## Implementation notes

First work over a finite subfamily retaining each declaration at least once.
Use a common refinement of its splitting covers, then a refinement fixing all
transition tables. The original declaration cover may have infinitely many
pieces. Each resulting isomorphism compares entire structures, so the same
opens suffice for operations, relations, domains, values and quantities.
-/

noncomputable section
namespace SHIGURE.FiniteCopy
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

variable [Finite U.Retained]

/-- On the first refinement the table cover gives a simultaneous splitting. -/
theorem of_frames [Finite K.Index] (D : CopyGlue.Frames K A)
    (fin : ∀ i (s : SortName (K.piece i)), Finite ((D.model i).obj.carrier s.val)) :
    split (theory U) (realize A) := by
  obtain ⟨C, hC⟩ := fixed_cover D fin
  refine ⟨C, fun k => ?_⟩
  obtain ⟨x, h⟩ := hC k
  exact ⟨readModel (CopyGlue.modelAt D x), modelAt_finite D fin x,
    ⟨(CopyGlue.recover D x (C.f k) h).some.symm⟩⟩

/-- The two refinements give a single open cover witnessing Chapter 4
splitting, with finite native labels, for an arbitrary declaration cover. -/
theorem simultaneous (K : DeclarationCover U) (X : Whole S U)
    (h : ∀ i, split (theory (K.piece i)) (restrictDeclarations (namesOfLE (K.subset i)) X)) :
    split (theory U) X := by
  letI : Finite (subcover K).Index := inferInstanceAs (Finite U.Retained)
  obtain ⟨C, hC⟩ := common (subcover K) X (fun d => h (K.index d.property))
  refine bind C ?_
  intro k
  obtain ⟨D, fin⟩ := hC k
  exact of_iso (eqToIso (realize_decompose _)) (of_frames D fin)

/-- Both directions of the local test for the finite copying class. -/
theorem split_iff (K : DeclarationCover U) (X : Whole S U) :
    split (theory U) X ↔
      ∀ i, split (theory (K.piece i)) (restrictDeclarations (namesOfLE (K.subset i)) X) :=
  ⟨fun h i => restrict (K.subset i) h, simultaneous K X⟩

/-- The resulting whole structure lies in the original copying category. -/
theorem copying_of_pieces (K : DeclarationCover U) (X : Whole S U)
    (h : ∀ i, split (theory (K.piece i)) (restrictDeclarations (namesOfLE (K.subset i)) X)) :
    zariskiCopyingProperty (theory U) S X :=
  copying _ (simultaneous K X h)

end SHIGURE.FiniteCopy
