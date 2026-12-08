import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Original carriers of polynomial total composition -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.SemanticChanges

private abbrev originalRow (X : Scheme.{u}) := schemeRows.row (op X)

/-- An equality transport after the two states preserves their carrier composite. -/
private theorem transport_onSort {X : Scheme.{u}} {S : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    {A B C D : LocallyFreePolynomialModels X S}
    (H : A ⟶ B) (K : B ⟶ C) (same : C = D) (s : S.signature.SortType) :
    HEq ((H ≫ K ≫ eqToHom same).onSort s) (H.onSort s ≫ K.onSort s) := by
  cases same
  simp only [eqToHom_refl, Category.comp_id, comp_onSort]
  rfl

/-- Before evaluating any representatives, remove the actual row compositor by
eliminating its object equality. The endpoint type follows that equality. -/
private theorem totalStateComp_heq {X : Scheme.{u}}
    {A B C : TotalCategory (originalRow X).toPseudoFunctor'}
    (H : A ⟶ B) (K : B ⟶ C) (s : A.base.obj.signature.SortType) :
    HEq ((totalState (originalRow X).toPseudoFunctor' (H ≫ K)).onSort s)
      (H.fiber.onSort s ≫
        (((originalRow X).map H.base.op).toFunctor.map K.fiber).onSort s) := by
  rw [totalState_comp, polynomialModeOrdinaryKappa_eq]
  exact transport_onSort H.fiber (((originalRow X).map H.base.op).toFunctor.map K.fiber) _ s

variable {X : Scheme.{u}} {P Q R : Theory.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  [IsEmpty R.signature.Rel] [IsEmpty R.signature.Partial]

private abbrev originalObject {S : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    (A : LocallyFreePolynomialModels X S) : TotalCategory (originalRow X).toPseudoFunctor' :=
  ⟨⟨S, inferInstance, inferInstance⟩, A⟩

private abbrev originalArrow {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (i : Interpretation S T)
    {A : LocallyFreePolynomialModels X S} {B : LocallyFreePolynomialModels X T}
    (H : A ⟶ B.interpretationPullback i) : originalObject A ⟶ originalObject B :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation i), H⟩

/-- The actual polynomial total composite retains the two original primitive carrier maps. -/
theorem totalComp_onSort (i : Interpretation P Q) (j : Interpretation Q R)
    {A : LocallyFreePolynomialModels X P} {B : LocallyFreePolynomialModels X Q}
    {C : LocallyFreePolynomialModels X R}
    (H : A ⟶ B.interpretationPullback i) (K : B ⟶ C.interpretationPullback j)
    (s : P.signature.SortType) :
    ((totalState (originalRow X).toPseudoFunctor'
      (originalArrow i (B := B) H ≫ originalArrow j (B := C) K)).onSort s) =
      H.onSort s ≫ K.onSort (i.onSort s) := by
  have state := totalStateComp_heq (originalArrow i (B := B) H) (originalArrow j (B := C) K) s
  change HEq _ (H.onSort s ≫ ((interpretationPullbackFunctor i).map K).onSort s) at state
  rw [interpretationPullbackFunctor_map_onSort] at state
  exact eq_of_heq state

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
