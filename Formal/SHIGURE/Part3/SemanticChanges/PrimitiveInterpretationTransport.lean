import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Primitive changes under interpretation representatives

Construction 7.5 and Theorem 7.6 identify mutually derivable interpretation
representatives without changing the independent endpoint models.

## Implementation notes

The raw output family is obtained only by casting the original carrier values
along equality of sort maps. Preservation is derived from the actual pullback
comparison and the proved raw-to-model correspondence. Thus no preservation
certificate for the new representative is an input, and the construction does
not select or regenerate carrier functions through an inverse equivalence.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveModelMap

open CategoryTheory

variable {S T : Theory.{u}} {i i' i'' : Interpretation S T}
  {A : Model S} {B : Model T}

/-- Theorem 7.6: the model arrow transported by the actual pullback equality. -/
def representativeModelHom (same : i.Equivalent i') (H : PrimitiveModelMap i A B) :
    A ⟶ i'.pullback.obj B :=
  H.toModelHom ≫ eqToHom (congrArg (fun F : Model T ⥤ Model S => F.obj B)
    (Interpretation.pullback_eq_of_equivalent same))

/-- The pullback equality acts only by the sort-map cast on original values. -/
theorem representativeModelHom_apply (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (representativeModelHom same H).hom.onSort s x =
      cast (congrArg B.obj.carrier (congrFun same.onSort_eq s)) (H.onSort s x) := by
  simp only [representativeModelHom, Model.comp_apply, Model.eqToHom_apply,
    toModelHom_apply]

/-- Construction 7.5: transport all raw maps to a mutually derivable representative.
The independent endpoint models and every original carrier value are retained. -/
def transportInterpretation (same : i.Equivalent i') (H : PrimitiveModelMap i A B) :
    PrimitiveModelMap i' A B :=
  ⟨fun s x => cast (congrArg B.obj.carrier (congrFun same.onSort_eq s)) (H.onSort s x),
    (preserves_iff_exists_modelHom _).2
      ⟨representativeModelHom same H, representativeModelHom_apply same H⟩⟩

/-- API normal form: representative transport casts exactly the supplied raw value. -/
@[simp] theorem transportInterpretation_apply (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (transportInterpretation same H).onSort s x =
      cast (congrArg B.obj.carrier (congrFun same.onSort_eq s)) (H.onSort s x) := rfl

/-- The raw transport recovers the full arrow transported along the pullback equality. -/
theorem transportInterpretation_toModelHom (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) :
    (transportInterpretation same H).toModelHom = representativeModelHom same H := by
  apply Model.hom_ext
  intro s x
  exact (representativeModelHom_apply same H s x).symm

/-- Changing to the identical representative returns the original raw map. -/
@[simp] theorem transportInterpretation_refl (H : PrimitiveModelMap i A B) :
    transportInterpretation (Interpretation.Equivalent.refl i) H = H := by
  apply ext
  intro s x
  simp only [transportInterpretation_apply, cast_eq]

/-- Two successive changes equal the direct change, including their raw carrier values. -/
theorem transportInterpretation_trans (first : i.Equivalent i') (second : i'.Equivalent i'')
    (H : PrimitiveModelMap i A B) :
    transportInterpretation second (transportInterpretation first H) =
      transportInterpretation (first.trans second) H := by
  apply ext
  intro s x
  simp only [transportInterpretation_apply, cast_cast]

/-- The reverse change after the forward change returns the entire raw record. -/
@[simp] theorem transportInterpretation_symm (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) :
    transportInterpretation same.symm (transportInterpretation same H) = H := by
  apply ext
  intro s x
  simp only [transportInterpretation_apply, cast_cast, cast_eq]

/-- The forward change after the reverse change returns the entire raw record. -/
@[simp] theorem transportInterpretation_symm' (same : i.Equivalent i')
    (H : PrimitiveModelMap i' A B) :
    transportInterpretation same (transportInterpretation same.symm H) = H := by
  apply ext
  intro s x
  simp only [transportInterpretation_apply, cast_cast, cast_eq]

/-- Theorem 7.6: equivalent actual interpretations present equivalent entire raw
map types at arbitrary independent endpoints. -/
def interpretationEquiv (same : i.Equivalent i') (A : Model S) (B : Model T) :
    PrimitiveModelMap i A B ≃ PrimitiveModelMap i' A B where
  toFun := transportInterpretation same
  invFun := transportInterpretation same.symm
  left_inv := transportInterpretation_symm same
  right_inv := transportInterpretation_symm' same

/-- Reading the representative equivalence retains each original carrier value by cast. -/
theorem interpretationEquiv_apply (same : i.Equivalent i') (H : PrimitiveModelMap i A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (interpretationEquiv same A B H).onSort s x =
      cast (congrArg B.obj.carrier (congrFun same.onSort_eq s)) (H.onSort s x) := rfl

/-- The equivalence has the same model-arrow transport as the raw construction. -/
theorem interpretationEquiv_toModelHom (same : i.Equivalent i') (H : PrimitiveModelMap i A B) :
    (interpretationEquiv same A B H).toModelHom = representativeModelHom same H :=
  transportInterpretation_toModelHom same H

end SHIGURE.SemanticChanges.PrimitiveModelMap
