import Formal.SHIGURE.Part1.ModelSemantics

/-! # Sort and carrier readout for quotient theory arrows

Interpretation equivalence retains the entire sort map. It therefore descends
to the actual quotient theory category, independently of a representative.
-/

universe u

namespace SHIGURE.Theory

open CategoryTheory

variable {S T U : Theory.{u}}

/-- The sort map of a quotient arrow is well-defined by interpretation equivalence. -/
def sortMap (f : S ⟶ T) : S.signature.SortType → T.signature.SortType :=
  Quotient.lift (fun i : Interpretation S T => i.onSort)
    (fun _ _ same => Interpretation.Equivalent.onSort_eq same) f

/-- Reading an interpretation class returns its original sort map. -/
theorem sortMap_ofInterpretation (f : Interpretation S T) :
    sortMap (ofInterpretation f) = f.onSort := rfl

/-- The identity quotient arrow retains each sort. -/
theorem sortMap_id (S : Theory.{u}) : sortMap (𝟙 S) = id := rfl

/-- Composition of quotient arrows composes the original sort maps in order. -/
theorem sortMap_comp (f : S ⟶ T) (g : T ⟶ U) :
    sortMap (f ≫ g) = sortMap g ∘ sortMap f :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

/-- Actual pullback carriers are the original carriers at the quotient sort map. -/
theorem modelPullback_carrier (f : S ⟶ T) (B : Model T) (s : S.signature.SortType) :
    ((modelPullback f).obj B).obj.carrier s = B.obj.carrier (sortMap f s) :=
  Quotient.inductionOn f fun _ => rfl

/-- The actual pullback arrow reads the original component, with both carrier
identifications explicitly retained. -/
theorem modelPullback_map_apply (f : S ⟶ T) {B C : Model T} (g : B ⟶ C)
    (s : S.signature.SortType) (x : ((modelPullback f).obj B).obj.carrier s) :
    cast (modelPullback_carrier f C s) (((modelPullback f).map g).hom.onSort s x) =
      g.hom.onSort (sortMap f s) (cast (modelPullback_carrier f B s) x) := by
  induction f using Quotient.inductionOn with
  | h f => rfl

end SHIGURE.Theory
