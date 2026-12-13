import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMatches
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextRestriction

/-! # Supported arithmetic Laws on a free chart restricted by primitive names

The comparison uses the original input order at every coefficient algebra.
Retained sorts have the same free modules and the same scalar map.
-/

universe u
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open RealizationFamilies DeclarationContext

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}

/-- The argument transport in `SignatureNames.restrict` undoes selection,
including at empty profiles and repeated occurrences of the same sort. -/
private theorem recover_inputs {X : P.signature.SortType → Type u}
    {Γ : List P.signature.SortType} (keep : Declaration.sorts Γ ⊆ U.declarations)
    (x : Assignment X Γ) :
    (Selected.map_context Γ keep ▸ Assignment.mapSorts (X := X) Subtype.val
      (Selected.selectAssignment (fun s _ => Equiv.refl (X s)) keep x) : Assignment X Γ) = x := by
  induction Γ with
  | nil => exact (Assignment.eq_empty _).trans (Assignment.eq_empty x).symm
  | cons s Γ ih =>
    have extend {Δ : List P.signature.SortType} (p : Δ = Γ)
        (a : X s) (y : Assignment X Δ) (z : Assignment X Γ) (h : (p ▸ y : Assignment X Γ) = z) :
        (congrArg (List.cons s) p ▸ Assignment.cons a y : Assignment X (s :: Γ)) =
          Assignment.cons a z := by
      cases p
      exact congrArg (Assignment.cons a) h
    let hs := keep (Declaration.sort_mem_sorts (s := s) List.mem_cons_self)
    let ht := (tailSortsSubset s Γ).trans keep
    rw [← Assignment.cons_head_tail x, Selected.selectAssignment_cons _ hs ht,
      Assignment.mapSorts_cons (X := X) Subtype.val]
    exact extend (Selected.map_context Γ ht) x.head _ x.tail (ih ht x.tail)

variable {k R : Type u} [CommRing k] [CommRing R]
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] {rank : P.signature.SortType → ℕ}
  (A : NaturalStructure R P.signature rank) (c : k →+* R)

/-- The named reduct satisfies `Matches` for the arithmetic of every free test algebra. -/
private theorem matches_restrict (U : DeclarationContext P) (S : Type u)
    [CommRing S] [Algebra R S] :
    Matches (U := U) (A.arithmetic c S) ((A.restrict (Selected.names U)).arithmetic c S)
      (fun s _ => Equiv.refl (Fin (rank s) → S)) where
  total f hf x := by
    let keep := operationInputs (U := U) (.total f) (Declaration.ofOperation_total_mem f hf)
    exact congrArg ((A.toStructure S).total f) (recover_inputs keep x).symm
  quantity q hq x := by
    let keep := operationInputs (U := U) (.quantity q) (Declaration.ofOperation_quantity_mem q hq)
    exact congrArg ((A.toStructure S).quantity q) (recover_inputs keep x).symm
  zero _ _ := rfl
  add _ _ _ _ := rfl
  scale _ _ _ _ := rfl

/-- Restriction of a free chart preserves and reflects every arithmetic Law
whose input sorts, output sort and primitive occurrences are retained. -/
theorem satisfiesLaw_select_iff (l : ArithmeticEquation k P.signature)
    (h : names l ⊆ U.declarations) :
    (A.restrict (Selected.names U)).satisfiesLaw c (ArithmeticSupport.select l h).2.2 ↔
      A.satisfiesLaw c l.2.2 := by
  refine forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact ((matches_restrict A c U S).satisfies l h).symm

end SHIGURE.PolynomialRealizations.ArithmeticSupport
