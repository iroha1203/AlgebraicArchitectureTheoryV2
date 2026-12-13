import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientTower
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportNerveCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientAssociativity
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientUnits

/-! # Both triangles and the three-stage comparison on actual ordinary Tensor raw paths -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

variable (n : ℕ)

/-- Project a rooted extension to its algebra to index the unit and associativity diagrams of
Theorem 7.7. -/
private abbrev coefficientTarget (S : Under R) := S.right

local notation "paths[" f "]" => rootedRawPathCoefficient E names rep rep_eq kept data f n
local notation "square[" f "]" => rootedRawPathCoefficient_evaluation E names rep rep_eq kept data f n
local notation "tower[" f "," g "]" => rootedRawPathCoefficientTower E names rep rep_eq kept data f g n
local notation "unit[" S "]" => rootedRawPathCoefficientUnit E names rep rep_eq kept data S n
local notation "native[" f "]" => rootedTotalCoefficient E names rep rep_eq kept data f
local notation "nativeTower[" f "," g "]" => rootedTotalCoefficientTower E names rep rep_eq kept data f g
local notation "nativeUnit[" S "]" => rootedTotalCoefficientUnit E names rep rep_eq kept data S

/-- Evaluate length-n raw paths at the rooted fixed structure to compare the coefficient pastes in
the native nerve of Theorem 7.7. -/
private abbrev evaluation (S : Under R) :=
  (fixedRawPathsEquivalence E names rep rep_eq kept (coefficientTarget S) (rootedData data S) n).functor

/-- Derive full faithfulness from the rooted path equivalence to reflect the native triangle and
associativity identities in Theorem 7.7. -/
private noncomputable abbrev faithful (S : Under R) :=
  Functor.FullyFaithful.ofFullyFaithful (evaluation E names rep rep_eq kept data n S)

local notation "readFaithfully[" S "]" => faithful E names rep rep_eq kept data n S

/-- Both comparisons on three actual raw transports agree after the original base associativity. -/
theorem rootedRawPathCoefficientTower_assoc {S T U V : Under R}
    (f : S ⟶ T) (g : T ⟶ U) (h : U ⟶ V) :
    (Functor.isoWhiskerRight (tower[f, g]) (paths[h]) ≪≫ tower[f ≫ g, h]) ≪≫
        eqToIso (congrArg (fun a : S ⟶ V => paths[a]) (Category.assoc f g h)) =
      Functor.associator (paths[f]) (paths[g]) (paths[h]) ≪≫
        (Functor.isoWhiskerLeft (paths[f]) (tower[g, h]) ≪≫ tower[f, g ≫ h]) :=
  EvaluatedTransport.lift_nerve_composition_coherence n
    (readFaithfully[U]) (readFaithfully[V]) (square[f]) (square[g]) (square[h])
    (square[f ≫ g]) (square[g ≫ h]) (square[(f ≫ g) ≫ h]) (square[f ≫ (g ≫ h)])
    (congrArg (fun a : S ⟶ V => paths[a]) (Category.assoc f g h))
    (congrArg (fun a : S ⟶ V => native[a]) (Category.assoc f g h))
    (congr_arg_heq (fun a : S ⟶ V => square[a]) (Category.assoc f g h))
    (nativeTower[f, g]) (nativeTower[g, h]) (nativeTower[f ≫ g, h]) (nativeTower[f, g ≫ h])
    (rootedTotalCoefficientTower_assoc E names rep rep_eq kept data f g h)

/-- The original coefficient unit on the source of a raw transport satisfies its left triangle. -/
theorem rootedRawPathCoefficientTower_left_unit {S T : Under R} (f : S ⟶ T) :
    tower[𝟙 S, f] ≪≫ eqToIso (congrArg (fun a : S ⟶ T => paths[a]) (Category.id_comp f)) =
      Functor.isoWhiskerRight (unit[S]) (paths[f]) ≪≫ Functor.leftUnitor (paths[f]) :=
  EvaluatedTransport.lift_nerve_left_unit_coherence n (readFaithfully[S]) (readFaithfully[T])
    (square[𝟙 S]) (square[f]) (square[𝟙 S ≫ f])
    (congrArg (fun a : S ⟶ T => paths[a]) (Category.id_comp f))
    (congrArg (fun a : S ⟶ T => native[a]) (Category.id_comp f))
    (congr_arg_heq (fun a : S ⟶ T => square[a]) (Category.id_comp f))
    (nativeUnit[S]) (nativeTower[𝟙 S, f])
    (rootedTotalCoefficientTower_leftUnit E names rep rep_eq kept data f)

/-- The original coefficient unit on the target of a raw transport satisfies its right triangle. -/
theorem rootedRawPathCoefficientTower_right_unit {S T : Under R} (f : S ⟶ T) :
    tower[f, 𝟙 T] ≪≫ eqToIso (congrArg (fun a : S ⟶ T => paths[a]) (Category.comp_id f)) =
      Functor.isoWhiskerLeft (paths[f]) (unit[T]) ≪≫ Functor.rightUnitor (paths[f]) :=
  EvaluatedTransport.lift_nerve_right_unit_coherence n (readFaithfully[T])
    (square[f]) (square[𝟙 T]) (square[f ≫ 𝟙 T])
    (congrArg (fun a : S ⟶ T => paths[a]) (Category.comp_id f))
    (congrArg (fun a : S ⟶ T => native[a]) (Category.comp_id f))
    (congr_arg_heq (fun a : S ⟶ T => square[a]) (Category.comp_id f))
    (nativeUnit[T]) (nativeTower[f, 𝟙 T])
    (rootedTotalCoefficientTower_rightUnit E names rep rep_eq kept data f)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
