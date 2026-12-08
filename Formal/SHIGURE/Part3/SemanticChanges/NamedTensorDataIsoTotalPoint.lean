import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorDataIsoNativeConsumers

/-! # Strict refixing of an actual tensor total object -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (R : CommAlgCat.{u} k)

/-- Refix the original model at the same theory index and include its actual
comparison in the total category. Its whole reduct is the supplied data iso. -/
def rebaseTotalPoint {D D' : TensorStructure R K} (e : D ≅ D')
    (A : FixedTotal E names rep rep_eq kept R D) :
    Σ B : FixedTotal E names rep rep_eq kept R D',
      {u : A.val ≅ B.val //
        (fixedTotalReduct E names rep rep_eq kept R).map u.hom ≫ eqToHom B.property =
          eqToHom A.property ≫ e.hom} := by
  rcases A with ⟨⟨i, A⟩, hA⟩
  let original : FixedTotal E names rep rep_eq kept R D := ⟨⟨i, A⟩, hA⟩
  let source := (fixedTotalObjectEquiv E names rep rep_eq kept R D).symm original
  let moved := rebasePoint (names i) R e source.2
  let target := fixedTotalObject E names rep rep_eq kept R D' i moved.1
  let comparison : original.val ≅ target.val :=
    (Pseudofunctor.CoGrothendieck.ι (mixedSemantics E R) i).mapIso moved.2.val
  refine ⟨target, comparison, ?_⟩
  change (fixedTotalReduct E names rep rep_eq kept R).map
      (NativeFixedReduct.verticalArrow (mixedModels E R) i moved.2.val.hom) ≫
        eqToHom moved.1.property =
      eqToHom source.2.property ≫ e.hom
  rw [fixedTotalReduct_vertical]
  exact moved.2.property

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
