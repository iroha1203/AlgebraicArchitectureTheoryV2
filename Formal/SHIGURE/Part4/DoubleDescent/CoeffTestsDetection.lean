import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEquations
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsProduct
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsDetection
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTests

/-! # Detection of the coefficient conditions by declaration restriction

## Implementation notes

Separate two questions. The diagonal and triple equations are
detected by faithfulness after exchanging pullbacks. Further tests,
such as Laws referring to domains, are only compared on genuine
pairwise descent data. Thus evaluating them needs no extension to
a family on which the cocycle has failed.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
open Transition.Family
universe t u v a b w c d e l
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  {I : Type w} (G : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{c,d})

/-- Restriction on the chart family and the pair family with its two comparisons. -/
abbrev Restriction (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
    (f : ∀ i, U i ⟶ X)
    (P : Charts F U ⥤ (∀ i, Charts (G i) U))
    (Q : Overlaps F f ⥤ (∀ i, Overlaps (G i) f)) :=
  Transition.Change (source F f) (target F f)
    (Functor.pi fun i => source (G i) f) (Functor.pi fun i => target (G i) f) P Q

/-- Extract the original transition at a declaration index. -/
abbrev read (f : ∀ i, U i ⟶ X) (i : I) :=
  atIndex (fun i => source (G i) f) (fun i => target (G i) f) i

variable {G}
  {P : Charts F U ⥤ (∀ i, Charts (G i) U)}
  {Q : Overlaps F f ⥤ (∀ i, Overlaps (G i) f)}
  {J : Charts F U ⥤ (∀ i, Charts (G i) U)}
  {R : Charts F (triples f) ⥤ (∀ i, Charts (G i) (triples f))}
  [J.Faithful] [R.Faithful] {A : Restriction G F f P Q}
  (W : Transition.Tests.Exchange A (equations F f)
    (productTests _ _ fun i => equations (G i) f) J R)

include W

/-- Unit and composition can be checked on all the restricted coefficient families. -/
theorem detect (B : Raw F f) :
    valid F f B ↔ ∀ i, valid (G i) f ((read G f i).obj (A.move B)) := by
  rw [← equations_iff, W.detect, productTests_iff]
  exact forall_congr' fun _ => equations_iff _ _ _

/-- Additional local tests need to be reflected only on normalized cocycles. -/
theorem detect_checked (L : ObjectProperty (Data F f))
    (M : ∀ i, ObjectProperty (Data (G i) f))
    (locality : ∀ B : Data F f, L B ↔
      ∀ i, M i (pairs ⟨(read G f i).obj (A.move (pack B).obj),
        (detect W _).mp (pack B).property i⟩)) (B : Raw F f) :
    checked L B ↔ ∀ i, checked (M i) ((read G f i).obj (A.move B)) := by
  constructor
  · rintro ⟨h, l⟩ i
    exact ⟨(detect W B).mp h i, (locality _).mp l i⟩
  · intro h
    have unit := (detect W B).mpr fun i => (h i).choose
    exact ⟨unit, (locality _).mpr fun i => (h i).choose_spec⟩

end SHIGURE.CoeffPairs.Nerve
