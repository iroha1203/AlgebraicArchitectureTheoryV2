import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathNativeComposition
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportCoherenceOfTargetEq

/-! # Theorem 7.7 on the two pure unit triangles of original copying paths

## Implementation notes

The original coefficient and context cells are equality transports. The
path cells are induced via fully faithful evaluation, so transport
uniqueness applies on the native nerve before reflecting to the raw paths.
-/

noncomputable section
universe u j h
namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory NativeCopyingTotalCellReadout EvaluatedTransport

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
  {small : SharedNames D U K} {large : SharedNames D V K}
  {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
  {L N : FixedTotal D small A ⥤ FixedTotal D large B}

/-- Reflect the source unit through the actual nerve evaluation. -/
private theorem pathLeftUnit {I : FixedTotal D small A ⥤ FixedTotal D small A}
    (unitCell : I ≅ 𝟭 _) (tower : I ⋙ L ≅ N) (same : N = L)
    (hunit : isoHomTransport unitCell) (htower : isoHomTransport tower) (n : ℕ) :
    fixedPathsAlongComposition D tower n ≪≫ eqToIso (congrArg (fun F => fixedPathsAlong D F n) same) =
      Functor.isoWhiskerRight (fixedPathsAlongUnit D unitCell n) (fixedPathsAlong D L n) ≪≫
        Functor.leftUnitor (fixedPathsAlong D L n) := by
  subst N
  apply lift_left_unit_coherence_of_target_eq
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D small A n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D large B n).functor)
    (fixedPathsAlong_evaluation D I n) (fixedPathsAlong_evaluation D L n)
    (fixedPathsAlong_evaluation D L n) rfl rfl HEq.rfl
    (fixedNerveAlongUnit D unitCell n) (fixedNerveAlongComposition D tower n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans (fixedNerveAlongComposition_transport D htower n)
      (isoHomTransport_eqToIso _)
  · exact isoHomTransport_trans
      (isoHomTransport_whiskerRight (fixedNerveAlongUnit_transport D hunit n) _)
      (isoHomTransport_leftUnitor _)

/-- Reflect the target unit through the same evaluation. -/
private theorem pathRightUnit {I : FixedTotal D large B ⥤ FixedTotal D large B}
    (unitCell : I ≅ 𝟭 _) (tower : L ⋙ I ≅ N) (same : N = L)
    (hunit : isoHomTransport unitCell) (htower : isoHomTransport tower) (n : ℕ) :
    fixedPathsAlongComposition D tower n ≪≫ eqToIso (congrArg (fun F => fixedPathsAlong D F n) same) =
      Functor.isoWhiskerLeft (fixedPathsAlong D L n) (fixedPathsAlongUnit D unitCell n) ≪≫
        Functor.rightUnitor (fixedPathsAlong D L n) := by
  subst N
  apply lift_right_unit_coherence_of_target_eq
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D large B n).functor)
    (fixedPathsAlong_evaluation D L n) (fixedPathsAlong_evaluation D I n)
    (fixedPathsAlong_evaluation D L n) rfl rfl HEq.rfl
    (fixedNerveAlongUnit D unitCell n) (fixedNerveAlongComposition D tower n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans (fixedNerveAlongComposition_transport D htower n)
      (isoHomTransport_eqToIso _)
  · exact isoHomTransport_trans
      (isoHomTransport_whiskerLeft _ (fixedNerveAlongUnit_transport D hunit n))
      (isoHomTransport_rightUnitor _)

/-- The two coefficient unit triangles on every original path of Theorem 7.7. -/
theorem fixedCoefficientPaths_unit_triangles (names : SharedNames D U K) (b : R ⟶ S)
    (hb : Copying.restrictStructure b.unop A = B) (n : ℕ) :
    let F := fixedCoefficientPaths D names b hb n
    (fixedCoefficientPathsComposition D names (𝟙 R) b (fixedCoefficientData_id A) hb n ≪≫
      eqToIso (congrArg (fun L => fixedPathsAlong D L n)
        (fixedCoefficientBetween_congr D names (Category.id_comp b)
          (fixedCoefficientData_comp (𝟙 R) b (fixedCoefficientData_id A) hb) hb)) =
      Functor.isoWhiskerRight (fixedCoefficientPathsUnit D names A n) F ≪≫ Functor.leftUnitor F) ∧
    (fixedCoefficientPathsComposition D names b (𝟙 S) hb (fixedCoefficientData_id B) n ≪≫
      eqToIso (congrArg (fun L => fixedPathsAlong D L n)
        (fixedCoefficientBetween_congr D names (Category.comp_id b)
          (fixedCoefficientData_comp b (𝟙 S) hb (fixedCoefficientData_id B)) hb)) =
      Functor.isoWhiskerLeft F (fixedCoefficientPathsUnit D names B n) ≪≫ Functor.rightUnitor F) :=
  ⟨pathLeftUnit D (fixedCoefficientUnit D names A)
    (fixedCoefficientComposition D names (𝟙 R) b (fixedCoefficientData_id A) hb)
    (fixedCoefficientBetween_congr D names (Category.id_comp b)
      (fixedCoefficientData_comp (𝟙 R) b (fixedCoefficientData_id A) hb) hb)
    (fixedCoefficientUnit_transport D names A)
    (fixedCoefficientComposition_transport D names (𝟙 R) b (fixedCoefficientData_id A) hb) n,
   pathRightUnit D (fixedCoefficientUnit D names B)
    (fixedCoefficientComposition D names b (𝟙 S) hb (fixedCoefficientData_id B))
    (fixedCoefficientBetween_congr D names (Category.comp_id b)
      (fixedCoefficientData_comp b (𝟙 S) hb (fixedCoefficientData_id B)) hb)
    (fixedCoefficientUnit_transport D names B)
    (fixedCoefficientComposition_transport D names b (𝟙 S) hb (fixedCoefficientData_id B)) n⟩

/-- Both supported context unit triangles on all original paths of Theorem 7.7. -/
theorem fixedContextPaths_unit_triangles (context : FixedContextSupport D small large)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    let L := fixedContextPaths D context data n
    (fixedContextPathsComposition D (FixedContextSupport.id D large) context data n =
      Functor.isoWhiskerRight (fixedContextPathsUnit D large data n) L ≪≫ Functor.leftUnitor L) ∧
    (fixedContextPathsComposition D context (FixedContextSupport.id D small) data n =
      Functor.isoWhiskerLeft L (fixedContextPathsUnit D small data n) ≪≫ Functor.rightUnitor L) := by
  constructor
  · simpa only [eqToIso_refl, Iso.trans_refl] using
      pathLeftUnit D (fixedContextUnit D large data)
        (fixedContextComposition D (FixedContextSupport.id D large) context data) rfl
        (fixedContextUnit_transport D large data)
        (fixedContextComposition_transport D (FixedContextSupport.id D large) context data) n
  · simpa only [eqToIso_refl, Iso.trans_refl] using
      pathRightUnit D (fixedContextUnit D small data)
        (fixedContextComposition D context (FixedContextSupport.id D small) data) rfl
        (fixedContextUnit_transport D small data)
        (fixedContextComposition_transport D context (FixedContextSupport.id D small) data) n

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
