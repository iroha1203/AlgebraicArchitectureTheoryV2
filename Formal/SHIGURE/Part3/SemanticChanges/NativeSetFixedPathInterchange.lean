import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedPathLaws
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeUnits
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeCoherence

/-! # 第7章定理7.7の集合方式。混合比較と二つの単位・合成

係数は集合方式の定数族、文脈は既存の支持付き固定行であり、
意味側の比較が等号による輸送であることから、充満忠実な経路評価を通して
元の混合比較について二方向の合成と単位を得る。
-/

universe u j h b bh
noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.NamedContext

open CategoryTheory Opposite SetTheory NativeCopyingTotalCellReadout EvaluatedTransport

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {S : ChosenInterpretations.{u} J} (D : Structure K) (B : Type b) [Category.{bh} B]
  {U V W : (NamedContext S K)ᵒᵖ} {Q Q' Q'' : B}

/-- Theorem 7.7 interchange helper. Full faithfulness of path evaluation at the chosen context
reflects equalities proved on semantic chains. -/
private abbrev fullAt (X : (NamedContext S K)ᵒᵖ) (n : ℕ) :=
  Functor.FullyFaithful.ofFullyFaithful (contextPathEvaluation D X n)

/-- Theorem 7.7 Set interchange step. The constant coefficient comparison and the two unitors
express the semantic mixed cell as equality transport. -/
private theorem mixedCell (f : U ⟶ V) (v : Q ⟶ Q') (n : ℕ) :
    isoHomTransport (coefficientContextNerve D B f v n) :=
  isoHomTransport_trans (isoHomTransport_whiskerRight (coefficientNerveId_transport D U.unop.theoryIndex B n v) _)
    (isoHomTransport_trans (isoHomTransport_leftUnitor _)
      (isoHomTransport_trans (isoHomTransport_symm (isoHomTransport_rightUnitor _))
        (isoHomTransport_symm (isoHomTransport_whiskerLeft _ (coefficientNerveId_transport D V.unop.theoryIndex B n v)))))

/-- Theorem 7.7 coefficient unit law. Evaluating the mixed cell for an identity coefficient arrow
lets the unit pass through a supported path restriction. -/
theorem coefficientContextPaths_coefficientUnit (f : U ⟶ V) (Q : B) (n : ℕ) :
    let L := contextPathTransport D f n
    Functor.isoWhiskerRight (coefficientPathsUnit U.unop.theoryIndex D B Q n) L ≪≫
        Functor.leftUnitor L =
      coefficientContextPaths D B f (𝟙 Q) n ≪≫
        (Functor.isoWhiskerLeft L (coefficientPathsUnit V.unop.theoryIndex D B Q n) ≪≫
          Functor.rightUnitor L) := by
  apply lift_interchange_left_unit (fullAt D U n) (fullAt D V n)
    (contextPathNaturality D f n)
    (coefficientNerve_naturality V.unop.theoryIndex D B (𝟙 Q) n)
    (coefficientNerve_naturality U.unop.theoryIndex D B (𝟙 Q) n)
    (coefficientNerveId V.unop.theoryIndex D B (𝟙 Q) n)
    (coefficientNerveId U.unop.theoryIndex D B (𝟙 Q) n)
    (coefficientContextNerve D B f (𝟙 Q) n)
  exact isoHomTransport_unique
    (isoHomTransport_trans (isoHomTransport_whiskerRight (coefficientNerveId_transport D U.unop.theoryIndex B n (𝟙 Q)) _)
      (isoHomTransport_leftUnitor _))
    (isoHomTransport_trans (mixedCell D B f (𝟙 Q) n)
      (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (coefficientNerveId_transport D V.unop.theoryIndex B n (𝟙 Q)))
        (isoHomTransport_rightUnitor _)))

/-- Theorem 7.7 context unit law. Faithful evaluation reduces removal of a reflexive restriction
across the constant coefficient action to the semantic unit. -/
theorem coefficientContextPaths_contextUnit (U : (NamedContext S K)ᵒᵖ) (v : Q ⟶ Q') (n : ℕ) :
    let L := coefficientPaths U.unop.theoryIndex D B v n
    Functor.isoWhiskerLeft L (contextPathsUnit D U n) ≪≫ Functor.rightUnitor L =
      coefficientContextPaths D B (𝟙 U) v n ≪≫
        (Functor.isoWhiskerRight (contextPathsUnit D U n) L ≪≫ Functor.leftUnitor L) := by
  apply lift_interchange_right_unit (fullAt D U n) (fullAt D U n)
    (coefficientNerve_naturality U.unop.theoryIndex D B v n)
    (contextPathNaturality D (𝟙 U) n) (contextPathNaturality D (𝟙 U) n)
    (contextNerveUnit D U n) (contextNerveUnit D U n) (coefficientContextNerve D B (𝟙 U) v n)
  have unitCell : isoHomTransport (contextNerveUnit D U n) := isoHomTransport_eqToIso _
  exact isoHomTransport_unique
    (isoHomTransport_trans (isoHomTransport_whiskerLeft _ unitCell) (isoHomTransport_rightUnitor _))
    (isoHomTransport_trans (mixedCell D B (𝟙 U) v n)
      (isoHomTransport_trans (isoHomTransport_whiskerRight unitCell _) (isoHomTransport_leftUnitor _)))

/-- Theorem 7.7 coefficient composition law. Evaluation compares the interchange for a composite
coefficient arrow with the two successive interchanges across one restriction. -/
theorem coefficientContextPaths_coefficientComposition (f : U ⟶ V) (v : Q ⟶ Q') (w : Q' ⟶ Q'') (n : ℕ) :
    let F := contextPathTransport D f n
    let L := coefficientPaths U.unop.theoryIndex D B v n
    let M := coefficientPaths U.unop.theoryIndex D B w n
    let P := coefficientPaths V.unop.theoryIndex D B v n
    let T := coefficientPaths V.unop.theoryIndex D B w n
    Functor.isoWhiskerRight (coefficientPathsComposition U.unop.theoryIndex D B v w n) F ≪≫
        coefficientContextPaths D B f (v ≫ w) n =
      Functor.associator L M F ≪≫ Functor.isoWhiskerLeft L (coefficientContextPaths D B f w n) ≪≫
        (Functor.associator L F T).symm ≪≫
        Functor.isoWhiskerRight (coefficientContextPaths D B f v n) T ≪≫
        Functor.associator F P T ≪≫
        Functor.isoWhiskerLeft F (coefficientPathsComposition V.unop.theoryIndex D B v w n) := by
  apply lift_interchange_upper_first (fullAt D U n) (fullAt D V n) (fullAt D V n)
    (contextPathNaturality D f n) (contextPathNaturality D f n) (contextPathNaturality D f n)
    (coefficientNerve_naturality U.unop.theoryIndex D B v n)
    (coefficientNerve_naturality U.unop.theoryIndex D B w n)
    (coefficientNerve_naturality U.unop.theoryIndex D B (v ≫ w) n)
    (coefficientNerve_naturality V.unop.theoryIndex D B v n)
    (coefficientNerve_naturality V.unop.theoryIndex D B w n)
    (coefficientNerve_naturality V.unop.theoryIndex D B (v ≫ w) n)
    (coefficientNerveComposition U.unop.theoryIndex D B v w n)
    (coefficientNerveComposition V.unop.theoryIndex D B v w n)
    (coefficientContextNerve D B f v n) (coefficientContextNerve D B f w n)
    (coefficientContextNerve D B f (v ≫ w) n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans (isoHomTransport_whiskerRight (coefficientNerveComposition_transport D U.unop.theoryIndex B n v w) _)
      (mixedCell D B f (v ≫ w) n)
  · exact isoHomTransport_trans (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (mixedCell D B f w n))
        (isoHomTransport_trans (isoHomTransport_symm (isoHomTransport_associator _ _ _))
          (isoHomTransport_trans (isoHomTransport_whiskerRight (mixedCell D B f v n) _)
            (isoHomTransport_trans (isoHomTransport_associator _ _ _)
              (isoHomTransport_whiskerLeft _ (coefficientNerveComposition_transport D V.unop.theoryIndex B n v w))))))

/-- Theorem 7.7 context composition law. The semantic mixed cells for two supported inclusions
determine the interchange across their composite on paths. -/
theorem coefficientContextPaths_contextComposition (f : U ⟶ V) (g : V ⟶ W) (v : Q ⟶ Q') (n : ℕ) :
    let F := contextPathTransport D f n
    let G := contextPathTransport D g n
    let L := coefficientPaths U.unop.theoryIndex D B v n
    let M := coefficientPaths V.unop.theoryIndex D B v n
    let P := coefficientPaths W.unop.theoryIndex D B v n
    Functor.associator L F G ≪≫ Functor.isoWhiskerLeft L (contextPathsComposition D f g n) ≪≫
        coefficientContextPaths D B (f ≫ g) v n =
      Functor.isoWhiskerRight (coefficientContextPaths D B f v n) G ≪≫
        Functor.associator F M G ≪≫ Functor.isoWhiskerLeft F (coefficientContextPaths D B g v n) ≪≫
        (Functor.associator F G P).symm ≪≫ Functor.isoWhiskerRight (contextPathsComposition D f g n) P := by
  apply lift_interchange_lower_first (fullAt D W n) (fullAt D V n) (fullAt D W n)
    (coefficientNerve_naturality U.unop.theoryIndex D B v n)
    (coefficientNerve_naturality V.unop.theoryIndex D B v n)
    (coefficientNerve_naturality W.unop.theoryIndex D B v n)
    (contextPathNaturality D f n) (contextPathNaturality D g n) (contextPathNaturality D (f ≫ g) n)
    (contextPathNaturality D f n) (contextPathNaturality D g n) (contextPathNaturality D (f ≫ g) n)
    (contextNerveComposition D f g n) (contextNerveComposition D f g n)
    (coefficientContextNerve D B f v n) (coefficientContextNerve D B g v n)
    (coefficientContextNerve D B (f ≫ g) v n)
  have ctxCell : isoHomTransport (contextNerveComposition D f g n) := isoHomTransport_eqToIso _
  apply isoHomTransport_unique
  · exact isoHomTransport_trans (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans (isoHomTransport_whiskerLeft _ ctxCell) (mixedCell D B (f ≫ g) v n))
  · exact isoHomTransport_trans (isoHomTransport_whiskerRight (mixedCell D B f v n) _)
      (isoHomTransport_trans (isoHomTransport_associator _ _ _)
        (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (mixedCell D B g v n))
          (isoHomTransport_trans (isoHomTransport_symm (isoHomTransport_associator _ _ _))
            (isoHomTransport_whiskerRight ctxCell _))))

end SHIGURE.SemanticChanges.NativeSetFixedTheory.NamedContext
