import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePairRoute
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeColumnPair
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeColumnUnit

/-! # Transport through specified coefficient comparisons

## Implementation notes

The model identifications are part of the original diagram.
Cancel them on the same labelled column before applying the
unit or compositor of the total coefficient action.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y Z : Scheme.{u}} {n : ℕ}

local notation "L" => Marked.freeModuleSheaf X n
local notation "K" => Marked.freeModuleSheaf Y n
local notation "N" => Marked.freeModuleSheaf Z n

/-- Undo a chosen identification of the marked model of Definition
8.5 before taking the unit of Theorem 8.6. -/
theorem identifiedPoint_unit {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (i : (nativePolynomialPullback (𝟙 X)).obj A ≅ B)
    (p : Points L A) (t : Points L B) (hi : map L i.hom (pullbackPoint (𝟙 X) n p) = t) :
    map L (i.inv ≫ (nativePolynomialPullbackUnit X).hom.app A) t = p := by
  rw [← hi, map_comp, Function.comp_apply]
  have h := congrFun ((functor L).mapIso i).hom_inv_id (pullbackPoint (𝟙 X) n p)
  exact (congrArg (map L ((nativePolynomialPullbackUnit X).hom.app A)) h).trans (pullbackPoint_unit p)

/-- For Theorem 8.6 the comparison from the iterated reading to
the direct reading respects every original labelled column. -/
theorem identifiedPoint_pair (f : Y ⟶ X) (g : Z ⟶ Y)
    {A : TotalCategory (sheafPolynomialDiagramSemantics X)}
    {B : TotalCategory (sheafPolynomialDiagramSemantics Y)}
    {C D : TotalCategory (sheafPolynomialDiagramSemantics Z)}
    (i : (nativePolynomialPullback f).obj A ≅ B)
    (j : (nativePolynomialPullback g).obj B ≅ C)
    (k : (nativePolynomialPullback (g ≫ f)).obj A ≅ D)
    (p : Points L A) (r : Points K B) (s : Points N C) (t : Points N D)
    (hi : map K i.hom (pullbackPoint f n p) = r)
    (hj : map N j.hom (pullbackPoint g n r) = s)
    (hk : map N k.hom (pullbackPoint (g ≫ f) n p) = t) :
    map N (PolynomialCandidateIndexedExecution.pairAt
      (nativePolynomialPullback f) (nativePolynomialPullback g) (nativePolynomialPullback (g ≫ f))
      (nativePullbackPair f g) A B C D i j k) s = t := by
  unfold PolynomialCandidateIndexedExecution.pairAt
  have h : map K i.inv r = pullbackPoint f n p := by
    rw [← hi]
    exact congrFun ((functor K).mapIso i).hom_inv_id (pullbackPoint f n p)
  have l : map N j.inv s = pullbackPoint g n r := by
    rw [← hj]
    exact congrFun ((functor N).mapIso j).hom_inv_id (pullbackPoint g n r)
  simp only [map_comp, Function.comp_apply, l, ← pullbackPoint_map, h, pullbackPoint_pair, hk]

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
