import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitNative
import Formal.SHIGURE.Part2.Recovery.PresentationRestriction

/-! # Copying the actual Chapter 3 models and reading arrows at a point

## Implementation notes

Use the strict isomorphism between the two native presentations of Chapter 3.
Its fully faithful functor lifts the pointwise map without changing the carriers
of retained sorts. This leaves no arbitrary extension of a missing sort to
compare on a smaller context.
-/

noncomputable section
namespace SHIGURE.CopyRead
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

/-- The equivalence with ordinary native models used for recovering morphisms. -/
def ordinary (U : DeclarationContext P) : Models U ≌ Model (theory U) :=
  CategoryTheory.Equivalence.mk (readFunctor U) (writeFunctor U)
    (eqToIso (read_comp_write U).symm) (eqToIso (write_comp_read U))

/-- The structure in the exact selected signature. -/
abbrev underlying (A : Models U) := ((readFunctor U).obj A).obj

/-- Copy an actual native model of the declaration context. -/
abbrev copied (S : Scheme.{u}) (A : Models U) := constantStructure S (underlying A)

variable {A B : Models U}

/-- Copy every native arrow. -/
def lift (S : Scheme.{u}) (f : A ⟶ B) : copied S A ⟶ copied S B :=
  constantStructureMap S ((readFunctor U).map f).hom

/-- On a retained sort the copied map is the original function on labels. -/
theorem lift_onSort (S : Scheme.{u}) (f : A ⟶ B) (s : SortName U) :
    (lift S f).onSort s = constantCarrierMap S (Models.onSort f s.val s.property) :=
  congrArg (constantCarrierMap S) (funext (readFunctor_onSort f s))

/-- Read an arbitrary structure map of copies at a specified point. -/
def atPoint (x : S) (m : copied S A ⟶ copied S B) : A ⟶ B :=
  (ordinary U).fullyFaithfulFunctor.preimage
    (ObjectProperty.homMk (ConstSplit.native m x))

/-- The pointwise reading has precisely the recovered native components. -/
theorem atPoint_onSort (x : S) (m : copied S A ⟶ copied S B) (s : SortName U) :
    Models.onSort (atPoint x m) s.val s.property = ConstSplit.read (m.onSort s) x := by
  have e : (readFunctor U).map (atPoint x m) =
      ObjectProperty.homMk (ConstSplit.native m x) :=
    (ordinary U).fullyFaithfulFunctor.map_preimage _
  funext a
  rw [← readFunctor_onSort (atPoint x m) s a, e]
  rfl

/-- Even a noninvertible arrow is recovered after copying. -/
theorem atPoint_lift (x : S) (f : A ⟶ B) : atPoint x (lift S f) = f := by
  apply Models.hom_ext
  intro s h a
  have e := atPoint_onSort x (lift S f) ⟨s, h⟩
  rw [lift_onSort] at e
  exact congrFun e a

end SHIGURE.CopyRead
