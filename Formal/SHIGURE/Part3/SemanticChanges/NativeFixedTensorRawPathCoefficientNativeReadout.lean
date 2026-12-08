import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientAdjacent
import Formal.SHIGURE.Part3.SemanticChanges.NativeRawPathAdjacentReadout

/-! # The whole native coefficient image and endpoint refixes of an ordinary tensor path -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory SHIGURE.ConstrainedChanges

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- A fixed comparison, including a path's chosen intermediate isomorphism,
reads as the whole native coefficient image after the two refix isomorphisms. -/
theorem rootedTotalCoefficient_nativeIso {S T : Under R} (f : S ⟶ T)
    {A B : FixedTotal E names rep rep_eq kept S.right (rootedData data S)} (e : A ≅ B) :
    let r := rootedTotalCoefficientInclusion E names rep rep_eq kept data f
    r.app A ≪≫ Functor.Fiber.fiberInclusion.mapIso
      ((rootedTotalCoefficient E names rep rep_eq kept data f).mapIso e) ≪≫
        (r.app B).symm =
      (mixedTotalCoefficientChange E f.right).mapIso (Functor.Fiber.fiberInclusion.mapIso e) := by
  dsimp only
  apply Iso.ext
  exact rootedTotalCoefficient_nativeMap E names rep rep_eq kept data f e.hom

private abbrev fixedAt (S : Under R) :=
  FixedTotal E names rep rep_eq kept S.right (rootedData data S)

private abbrev rawEvaluation (S : Under R) :
    FixedRawChangeGroupoid E names rep rep_eq kept S.right (rootedData data S) ⥤
      ChangeGroupoid (fixedAt E names rep rep_eq kept data S) :=
  fixedRawChangeEvaluation E names rep rep_eq kept S.right (rootedData data S)

private abbrev nativeReadout {S T : Under R} (f : S ⟶ T) {n : ℕ}
    (X : FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n) (i : Fin n) :=
  generalPathMap_adjacent_readout
    (C := fixedAt E names rep rep_eq kept data S) (D := fixedAt E names rep rep_eq kept data T)
    (C' := TotalCategory (mixedSemantics E S.right)) (D' := TotalCategory (mixedSemantics E T.right))
    (rawEvaluation E names rep rep_eq kept data S) (rawEvaluation E names rep rep_eq kept data T)
    (rootedTotalCoefficient E names rep rep_eq kept data f)
    (rootedRawChangeCoefficient E names rep rep_eq kept data f)
    (rootedRawChangeCoefficient_evaluation E names rep rep_eq kept data f)
    (rootedTotalCoefficientInclusion E names rep rep_eq kept data f) X i

/-- Reading the actual rooted path through both original refixes gives the native ambient image of
its adjacent composite, including both chosen endpoint identifications. -/
theorem rootedRawPathCoefficient_nativeAdjacent {S T : Under R} (f : S ⟶ T) {n : ℕ}
    (X : FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n) (i : Fin n) :
    type_of% (nativeReadout E names rep rep_eq kept data f X i) :=
  nativeReadout E names rep rep_eq kept data f X i

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
