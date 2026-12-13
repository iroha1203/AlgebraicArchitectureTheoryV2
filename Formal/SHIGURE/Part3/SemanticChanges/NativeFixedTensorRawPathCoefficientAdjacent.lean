import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficients

/-! # The exact fixed adjacent arrow in a transported ordinary tensor path -/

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

/-- For Theorem 7.7, form the total category at a base algebra extension with the prescribed names
and transported fixed datum. -/
private abbrev fixedAt (S : Under R) :=
  FixedTotal E names rep rep_eq kept S.right (rootedData data S)

/-- Evaluate each primitive change with the chosen representatives at the rooted datum to read the
actual adjacent arrow in Theorem 7.7. -/
private abbrev rawEvaluation (S : Under R) :
    FixedRawChangeGroupoid E names rep rep_eq kept S.right (rootedData data S) ⥤
      ChangeGroupoid (fixedAt E names rep rep_eq kept data S) :=
  fixedRawChangeEvaluation E names rep rep_eq kept S.right (rootedData data S)

local notation "adjacentReadout[" S "," T "," f "," X "," i "]" =>
  generalPathMap_adjacent
    (C := fixedAt E names rep rep_eq kept data S) (D := fixedAt E names rep rep_eq kept data T)
    (rawEvaluation E names rep rep_eq kept data S) (rawEvaluation E names rep rep_eq kept data T)
    (rootedTotalCoefficient E names rep rep_eq kept data f)
    (rootedRawChangeCoefficient E names rep rep_eq kept data f)
    (rootedRawChangeCoefficient_evaluation E names rep rep_eq kept data f) X i

/-- The adjacent path arrow under the actual coefficient action reads the whole native fixed arrow,
including the original source and target identifications. -/
theorem rootedRawPathCoefficient_adjacent {S T : Under R} (f : S ⟶ T) {n : ℕ}
    (X : FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n) (i : Fin n) :
    type_of% (adjacentReadout[S, T, f, X, i]) :=
  adjacentReadout[S, T, f, X, i]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
