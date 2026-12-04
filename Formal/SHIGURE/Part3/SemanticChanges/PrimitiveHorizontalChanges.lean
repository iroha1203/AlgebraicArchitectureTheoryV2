import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps
import Formal.SHIGURE.Part1.TotalModels

/-! # Horizontal composition of raw primitive changes

The input consists of independent models and primitive carrier equations along
two actual interpretations. The composite carrier uses the middle component at
the translated source sort. Its preservation is derived from the previously
proved correspondence with actual model maps and the actual pullback comparison.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T U : Theory.{u}} {i : Interpretation S T} {j : Interpretation T U}
  {A : Model S} {B : Model T} {C : Model U}

/-- The actual model composite includes the original pullback composition comparison. -/
def primitiveHorizontalModelHom (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) : A ⟶ (j.comp i).pullback.obj C :=
  H.toModelHom ≫ i.pullback.map K.toModelHom ≫
    eqToHom (congrArg (fun F : Model U ⥤ Model S => F.obj C)
      (Interpretation.pullback_comp j i).symm)

/-- The comparison acts as identity on the original carrier at each translated sort. -/
@[simp] theorem primitiveHorizontalModelHom_apply (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (primitiveHorizontalModelHom H K).hom.onSort s x =
      K.onSort (i.onSort s) (H.onSort s x) := by
  simp only [primitiveHorizontalModelHom, Model.comp_apply, Model.eqToHom_apply,
    Interpretation.pullback_map_apply, PrimitiveModelMap.toModelHom_apply]
  rfl

/-- Raw horizontal composition retains the original carrier formula as its data. -/
def primitiveHorizontal (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) : PrimitiveModelMap (j.comp i) A C :=
  ⟨fun s x => K.onSort (i.onSort s) (H.onSort s x),
    (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
      ⟨primitiveHorizontalModelHom H K, primitiveHorizontalModelHom_apply H K⟩⟩

/-- Horizontal composition evaluates at the translated middle sort, for every carrier input. -/
@[simp] theorem primitiveHorizontal_apply (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (primitiveHorizontal H K).onSort s x = K.onSort (i.onSort s) (H.onSort s x) := rfl

/-- Recovering the model arrow gives exactly the composite with its pullback comparison. -/
theorem primitiveHorizontal_toModelHom (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) :
    (primitiveHorizontal H K).toModelHom = primitiveHorizontalModelHom H K := by
  apply Model.hom_ext
  intro s x
  exact (primitiveHorizontalModelHom_apply H K s x).symm

end SHIGURE.SemanticChanges
