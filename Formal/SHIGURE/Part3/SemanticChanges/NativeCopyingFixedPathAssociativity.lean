import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNervePastingTransport
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportCompositionCoherence

/-! # Associativity of genuine native equality cells on all original fixed paths -/

noncomputable section

universe u j h

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory NativeCopyingTotalCellReadout
open EvaluatedTransport

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W X : D.ClosedContextFamily} {P Q R S : Scheme.{u}ᵒᵖ}
  {names₀ : SharedNames D U K} {names₁ : SharedNames D V K}
  {names₂ : SharedNames D W K} {names₃ : SharedNames D X K}
  {A : SheafStructure K (Scheme.zariskiTopology.over P.unop)}
  {B : SheafStructure K (Scheme.zariskiTopology.over Q.unop)}
  {C : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {E : SheafStructure K (Scheme.zariskiTopology.over S.unop)}

/-- The original evaluation equivalence from fixed raw paths to the native nerve. -/
private abbrev eval (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over P.unop)) (n : ℕ) :=
  (fixedRawPathsEquivalence D names data n).functor

/-- Faithfulness of evaluation reflects equal maps of fixed raw paths. -/
private abbrev faithful (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over P.unop)) (n : ℕ) :=
  Functor.FullyFaithful.ofFullyFaithful (eval D names data n)

variable {L : FixedTotal D names₀ A ⥤ FixedTotal D names₁ B}
  {M : FixedTotal D names₁ B ⥤ FixedTotal D names₂ C}
  {N : FixedTotal D names₂ C ⥤ FixedTotal D names₃ E}
  {LM : FixedTotal D names₀ A ⥤ FixedTotal D names₂ C}
  {MN : FixedTotal D names₁ B ⥤ FixedTotal D names₃ E}
  {T : FixedTotal D names₀ A ⥤ FixedTotal D names₃ E}

/-- Associativity on all original fixed paths follows from the actual
nature of their native cells, with both original compositions on display. -/
theorem fixedPathsAlongComposition_assoc
    (first : L ⋙ M ≅ LM) (second : M ⋙ N ≅ MN)
    (left : LM ⋙ N ≅ T) (right : L ⋙ MN ≅ T)
    (hFirst : isoHomTransport first) (hSecond : isoHomTransport second)
    (hLeft : isoHomTransport left) (hRight : isoHomTransport right) (n : ℕ) :
    Functor.isoWhiskerRight (fixedPathsAlongComposition D first n) (fixedPathsAlong D N n) ≪≫
        fixedPathsAlongComposition D left n =
      Functor.associator (fixedPathsAlong D L n) (fixedPathsAlong D M n) (fixedPathsAlong D N n) ≪≫
        Functor.isoWhiskerLeft (fixedPathsAlong D L n) (fixedPathsAlongComposition D second n) ≪≫
        fixedPathsAlongComposition D right n := by
  apply lift_composition_coherence (faithful D names₂ C n) (faithful D names₃ E n)
    (fixedPathsAlong_evaluation D L n) (fixedPathsAlong_evaluation D M n) (fixedPathsAlong_evaluation D N n)
    (fixedPathsAlong_evaluation D LM n) (fixedPathsAlong_evaluation D MN n)
    (fixedPathsAlong_evaluation D T n)
    (fixedNerveAlongComposition D first n) (fixedNerveAlongComposition D second n)
    (fixedNerveAlongComposition D left n) (fixedNerveAlongComposition D right n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_whiskerRight (fixedNerveAlongComposition_transport D hFirst n) _)
      (fixedNerveAlongComposition_transport D hLeft n)
  · exact isoHomTransport_trans
      (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans
        (isoHomTransport_whiskerLeft _ (fixedNerveAlongComposition_transport D hSecond n))
        (fixedNerveAlongComposition_transport D hRight n))

/-- If the two composite native functors are identified by the actual
coefficient or context associativity, their raw compositions agree after
the same endpoint transport. -/
theorem fixedPathsAlongComposition_assoc_of_target_eq
    {T' : FixedTotal D names₀ A ⥤ FixedTotal D names₃ E}
    (first : L ⋙ M ≅ LM) (second : M ⋙ N ≅ MN)
    (left : LM ⋙ N ≅ T) (right : L ⋙ MN ≅ T') (same : T = T')
    (hFirst : isoHomTransport first) (hSecond : isoHomTransport second)
    (hLeft : isoHomTransport left) (hRight : isoHomTransport right) (n : ℕ) :
    (Functor.isoWhiskerRight (fixedPathsAlongComposition D first n) (fixedPathsAlong D N n) ≪≫
        fixedPathsAlongComposition D left n) ≪≫
        eqToIso (congrArg (fun F => fixedPathsAlong D F n) same) =
      Functor.associator (fixedPathsAlong D L n) (fixedPathsAlong D M n) (fixedPathsAlong D N n) ≪≫
        Functor.isoWhiskerLeft (fixedPathsAlong D L n) (fixedPathsAlongComposition D second n) ≪≫
        fixedPathsAlongComposition D right n := by
  subst T'
  simpa only [eqToIso_refl, Iso.trans_refl] using
    fixedPathsAlongComposition_assoc D first second left right hFirst hSecond hLeft hRight n

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
