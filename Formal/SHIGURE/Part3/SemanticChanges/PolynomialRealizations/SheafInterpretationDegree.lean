import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-! # Intrinsic exact degree conditions on original replacement terms

The independently defined term natural map uses the original total evaluator
and every original typed input position. Its generic affine degree predicate
is equivalent to boundedness of the actual interpretation pullback. Arbitrary
scheme pullback preserves this condition through the actual coefficient/theory
square. No global degree choice, preservation certificate or common frame is
included in the unbounded model or interpretation data.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory

/-- Retyping an arbitrary assignment commutes with arbitrary component maps, before any scheme is supplied. -/
private theorem assignment_retype_map {σ τ : Type u} (C D : τ → Type u)
    (sorts : σ → τ) (Γ : List σ) (maps : ∀ t, C t → D t)
    (xs : Assignment (fun s => C (sorts s)) Γ) :
    (Assignment.mapSorts (X := C) (Γ := Γ) sorts xs).map maps =
      Assignment.mapSorts (X := D) (Γ := Γ) sorts
        (xs.map (fun s => maps (sorts s))) :=
  (Assignment.mapSorts_map (S := σ) (T := τ) (X := C) (Y := D) (Γ := Γ) sorts xs maps).symm

namespace SheafPolynomialStructure

variable {X : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- Original term evaluation retyped at the original source positions, including merged sort maps. -/
def translatedTermNaturalMap (A : SheafPolynomialStructure X sig)
    {σ : Type u} (sorts : σ → sig.SortType) {Γ : List σ} {s : σ}
    (t : Term sig (Γ.map sorts) (sorts s)) :
    SheafNaturalMap (polynomialInputModule (fun s => A.carrier (sorts s)) Γ) (A.carrier (sorts s)) where
  app Y g x := t.totalValue (A.toStructure Y g)
    (Assignment.mapSorts (X := fun r : sig.SortType => ModulePoint (A.carrier r) g)
      (Γ := Γ) sorts (polynomialInputPointEquiv (fun s : σ => A.carrier (sorts s)) Γ g x))
  naturality {W W'} g f x := by
    rw [A.term_totalValue_test_naturality]
    apply congrArg (t.totalValue (A.toStructure W' (f ≫ g)))
    let xs : Assignment (fun s : σ => ModulePoint (A.carrier (sorts s)) g) Γ :=
      polynomialInputPointEquiv (fun s : σ => A.carrier (sorts s)) Γ g x
    have permutes := assignment_retype_map
      (fun r : sig.SortType => ModulePoint (A.carrier r) g)
      (fun r : sig.SortType => ModulePoint (A.carrier r) (f ≫ g)) sorts Γ
      (fun r : sig.SortType => modulePointPullback g f (A.carrier r)) xs
    have pulls := polynomialInputPointEquiv_pullback
      (X := X) (S := σ) (T := W) (T' := W')
      (fun s : σ => A.carrier (sorts s)) Γ g f x
    exact permutes.trans (congrArg
      (fun ys : Assignment (fun s : σ => ModulePoint (A.carrier (sorts s)) (f ≫ g)) Γ =>
        Assignment.mapSorts (X := fun r : sig.SortType => ModulePoint (A.carrier r) (f ≫ g))
          (Γ := Γ) sorts ys) pulls.symm)

/-- The independent family is the original term natural map at its retyped whole input point. -/
theorem translatedTermNaturalMap_app (A : SheafPolynomialStructure X sig)
    {σ : Type u} (sorts : σ → sig.SortType) {Γ : List σ} {s : σ}
    (t : Term sig (Γ.map sorts) (sorts s)) (Y : Scheme.{u}) (g : Y ⟶ X) (x) :
    (A.translatedTermNaturalMap sorts t).app Y g x =
      (A.termNaturalMap t).app Y g
        ((polynomialInputPointEquiv A.carrier (Γ.map sorts) g).symm
          (Assignment.mapSorts (X := fun r : sig.SortType => ModulePoint (A.carrier r) g)
            (Γ := Γ) sorts (polynomialInputPointEquiv (fun s : σ => A.carrier (sorts s)) Γ g x))) := by
  change t.totalValue (A.toStructure Y g) _ = t.totalValue (A.toStructure Y g)
    (polynomialInputPointEquiv _ _ g ((polynomialInputPointEquiv _ _ g).symm _))
  rw [Equiv.apply_symm_apply]

end SheafPolynomialStructure

variable {X Y : Scheme.{u}} {S T V : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]

/-- Exact intrinsic generic degree tests on the original replacement terms, independent of their pullback. -/
def SheafTranslationDegreeAt (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (d : SheafPolynomialDegreeBounds S.signature) : Prop :=
  (∀ op, HasSheafDegreeLE _ _ (d.total op)
    (A.str.translatedTermNaturalMap (Γ := (S.signature.totalArity op).inputs)
      (s := (S.signature.totalArity op).output) i.onSort (i.translation.operation (.total op)))) ∧
    ∀ q, HasSheafDegreeLE _ _ (d.quantity q)
      (A.str.translatedTermNaturalMap (Γ := (S.signature.quantityArity q).inputs)
        (s := (S.signature.quantityArity q).output) i.onSort (i.translation.operation (.quantity q)))

namespace LocallyFreePolynomialModels

/-- The whole actual total primitive is the original replacement term's independent natural map. -/
theorem interpretationPullback_total_naturalMap (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (op : S.signature.Total) :
    (A.interpretationPullback i).str.total op =
      A.str.translatedTermNaturalMap (Γ := (S.signature.totalArity op).inputs)
        (s := (S.signature.totalArity op).output) i.onSort (i.translation.operation (.total op)) := by
  apply SheafNaturalMap.ext
  intro W g x
  let xs := polynomialInputPointEquiv (fun s => A.str.carrier (i.onSort s))
    (S.signature.totalArity op).inputs g x
  have native := A.interpretationPullback_total_value i W g op xs
  change ((A.interpretationPullback i).str.total op).app W g
      ((polynomialInputPointEquiv _ _ g).symm
        (polynomialInputPointEquiv _ _ g x)) =
    (A.str.translatedTermNaturalMap (Γ := (S.signature.totalArity op).inputs)
      (s := (S.signature.totalArity op).output) i.onSort (i.translation.operation (.total op))).app W g x
    at native
  simpa only [Equiv.symm_apply_apply] using native

/-- Marked quantities retain their own original replacement terms and output sorts as whole natural maps. -/
theorem interpretationPullback_quantity_naturalMap (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (q : S.signature.Quantity) :
    (A.interpretationPullback i).str.quantity q =
      A.str.translatedTermNaturalMap (Γ := (S.signature.quantityArity q).inputs)
        (s := (S.signature.quantityArity q).output) i.onSort (i.translation.operation (.quantity q)) := by
  apply SheafNaturalMap.ext
  intro W g x
  let xs := polynomialInputPointEquiv (fun s => A.str.carrier (i.onSort s))
    (S.signature.quantityArity q).inputs g x
  have native := A.interpretationPullback_quantity_value i W g q xs
  change ((A.interpretationPullback i).str.quantity q).app W g
      ((polynomialInputPointEquiv _ _ g).symm
        (polynomialInputPointEquiv _ _ g x)) =
    (A.str.translatedTermNaturalMap (Γ := (S.signature.quantityArity q).inputs)
      (s := (S.signature.quantityArity q).output) i.onSort (i.translation.operation (.quantity q))).app W g x
    at native
  simpa only [Equiv.symm_apply_apply] using native

/-- Exact original-term degree tests are equivalent to bounds on the actual Law-carrying model pullback. -/
theorem interpretationPullback_hasDegreeBounds_iff (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (d : SheafPolynomialDegreeBounds S.signature) :
    (A.interpretationPullback i).str.HasDegreeBounds d ↔ SheafTranslationDegreeAt i A d := by
  constructor
  · intro bounded
    constructor
    · intro op
      rw [← interpretationPullback_total_naturalMap i A op]
      exact bounded.1 op
    · intro q
      rw [← interpretationPullback_quantity_naturalMap i A q]
      exact bounded.2 q
  · intro terms
    constructor
    · intro op
      rw [interpretationPullback_total_naturalMap i A op]
      exact terms.1 op
    · intro q
      rw [interpretationPullback_quantity_naturalMap i A q]
      exact terms.2 q

/-- A separately proved exact term bound returns the original bounded model type with all original Laws. -/
def boundedInterpretationPullback (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (d : SheafPolynomialDegreeBounds S.signature) (fits : SheafTranslationDegreeAt i A d) :
    SheafPolynomialModel X S (A.1 ∘ i.onSort) d :=
  (A.interpretationPullback i).toBounded d ((A.interpretationPullback_hasDegreeBounds_iff i d).2 fits)

/-- Forgetting the separately verified bound retains the whole original unrestricted pullback object. -/
@[simp] theorem ofBounded_boundedInterpretationPullback (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (d : SheafPolynomialDegreeBounds S.signature)
    (fits : SheafTranslationDegreeAt i A d) :
    ofBounded (A.boundedInterpretationPullback i d fits) = A.interpretationPullback i :=
  ofBounded_toBounded _ _ _

end LocallyFreePolynomialModels

/-- Identity replacement terms impose exactly the original independent primitive degree bounds. -/
theorem sheafTranslationDegreeAt_identity_iff (A : LocallyFreePolynomialModels X T)
    (d : SheafPolynomialDegreeBounds T.signature) :
    SheafTranslationDegreeAt (Interpretation.identity T) A d ↔ A.str.HasDegreeBounds d := by
  rw [← LocallyFreePolynomialModels.interpretationPullback_hasDegreeBounds_iff,
    LocallyFreePolynomialModels.interpretationPullback_identity]

/-- Composite exact tests are precisely successive tests on the actual intermediate pullback. -/
theorem sheafTranslationDegreeAt_comp_iff (v : Interpretation T V) (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X V) (d : SheafPolynomialDegreeBounds S.signature) :
    SheafTranslationDegreeAt (v.comp i) A d ↔ SheafTranslationDegreeAt i (A.interpretationPullback v) d := by
  rw [← LocallyFreePolynomialModels.interpretationPullback_hasDegreeBounds_iff,
    ← LocallyFreePolynomialModels.interpretationPullback_hasDegreeBounds_iff,
    LocallyFreePolynomialModels.interpretationPullback_comp]

/-- Every scheme coefficient change preserves the exact intrinsic term-degree condition without flatness. -/
theorem SheafTranslationDegreeAt.pullback {i : Interpretation S T}
    {A : LocallyFreePolynomialModels X T} {d : SheafPolynomialDegreeBounds S.signature}
    (fits : SheafTranslationDegreeAt i A d) (f : Y ⟶ X) :
    SheafTranslationDegreeAt i (A.pullback f) d := by
  apply ((A.pullback f).interpretationPullback_hasDegreeBounds_iff i d).1
  have bounded := (A.interpretationPullback_hasDegreeBounds_iff i d).2 fits
  have pulled := SheafPolynomialStructure.HasDegreeBounds.pullback (A := (A.interpretationPullback i).str) f
    (fun s => ((A.interpretationPullback i).2.property.1 s).1) d bounded
  change (((A.interpretationPullback i).pullback f).str.HasDegreeBounds d) at pulled
  rw [LocallyFreePolynomialModels.pullback_interpretation f i A] at pulled
  exact pulled

end SHIGURE.PolynomialRealizations
