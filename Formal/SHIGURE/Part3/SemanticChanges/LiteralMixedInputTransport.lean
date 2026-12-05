import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedHInputs
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedTranslatedSyntax

/-! # Original target inputs under mixed context transport

The whole target tuple is read at its original positions, independently of
injectivity of either sort map. The context and carrier transports are proved
for independent maps first, then used for every actual representative.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The same completed raw functions, read at any representative's original target sorts. -/
def completeHFor (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    CarrierMaps i A.model B.model :=
  fun s x => cast (congrArg B.model.obj.carrier (congrFun (interpretation_onSort f i same) s).symm)
    (completeMaps f D A B H s x)

/-- Reading the completed representative family returns its original quotient-indexed value. -/
theorem completeHFor_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (congrArg B.model.obj.carrier (congrFun (interpretation_onSort f i same) s))
      (completeHFor f D A B H i same s x) = completeMaps f D A B H s x := by
  simp only [completeHFor, cast_cast, cast_eq]

/-- The canonical representative reads the already constructed canonical carrier family. -/
theorem completeHFor_representative (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    completeHFor f D A B H (representative f) (representative_eq f) = completeH f D A B H := rfl

/-- Tuple API helper: equality of sort maps transports every original input position through the translated context. -/
private theorem translated_input_pull
    {S T U : Type u} {X : S → Type u} {Y : T → Type u} {Z : U → Type u}
    (g : T → U) (carriers : ∀ t, Z (g t) = Y t)
    {a b : S → T} (e : a = b)
    (h : ∀ s, X s → Y (b s)) {Γ : List S} (xs : Assignment X Γ) :
    let context : (Γ.map a).map g = Γ.map (g ∘ b) := by rw [List.map_map, e]
    let low : ∀ s, X s → Y (a s) := fun s x =>
      cast (congrArg Y (congrFun e s).symm) (h s x)
    let values : Assignment Z (Γ.map (g ∘ b)) :=
      (xs.map (fun s x => cast (carriers (b s)).symm (h s x))).mapSorts (g ∘ b)
    values.pull (Renaming.castContext context) =
      writeAssignment g carriers ((xs.map low).mapSorts a) := by
  cases e
  dsimp only
  rw [Assignment.mapSorts_comp_pull]
  unfold writeAssignment
  exact congrArg (Assignment.mapSorts g)
    (Assignment.mapSorts_map a (xs.map h) (fun t => cast (carriers t).symm))

/-- Reading the actual mixed H input tuple in a representative's context recovers every original target input. -/
theorem mappedInput_pull (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    {Γ : List P.theory.signature.SortType} (xs : Assignment A.model.obj.carrier Γ) :
    (mappedInput f D A B H xs).pull (Renaming.castContext (translatedContext_eq f i same Γ)) =
      writeAssignment (rightSort P Q) (right_carrier D A B)
        ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort) :=
  translated_input_pull (rightSort P Q) (right_carrier D A B)
    (interpretation_onSort f i same) (completeMaps f D A B H) xs

end SHIGURE.SemanticChanges.LiteralMixed
