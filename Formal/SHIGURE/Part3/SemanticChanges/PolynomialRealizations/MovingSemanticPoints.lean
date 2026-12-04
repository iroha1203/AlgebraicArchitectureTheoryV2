import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingKernelModels

/-! # Independent semantic points of a moving polynomial chart

Both endpoints are independently chosen lawful natural models. The change
preserves their original primitives, and their actual closed reducts agree
with the prescribed data on every test algebra. No coordinate or quotient
point is part of these semantic inputs.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {S : Type u} [CommRing S] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData S i m n K ρ)

/-- Independent bounded models and an actual fixed natural change with common closed data. -/
structure MovingSemanticPoint where
  source : NaturalModel S (equationTheory E₀) m
  target : NaturalModel S (equationTheory E₁) n
  sourceBound : source.val.HasDegreeBounds d₀
  targetBound : target.val.HasDegreeBounds d₁
  change : FixedNaturalLinearChange i source target D.fixedSorts D.fixedRanks
  sourceFixed :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    ∀ (U : Type u) [CommRing U] [Algebra S U],
      D.sourceNames.val.restrict (source.evaluate U).obj = D.data.toStructure U
  targetFixed :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    ∀ (U : Type u) [CommRing U] [Algebra S U],
      D.targetNames.val.restrict (target.evaluate U).obj = D.data.toStructure U

namespace MovingSemanticPoint

variable {E₀ E₁ d₀ d₁ D}

/-- Whole endpoint structures and the complete matrix determine the independent semantic point. -/
@[ext] theorem ext {p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D}
    (hs : p.source.val = q.source.val) (ht : p.target.val = q.target.val)
    (hH : p.change.val.val.matrices = q.change.val.val.matrices) : p = q := by
  cases p with
  | mk a b ab bb h af bf =>
    cases q with
    | mk c d cb db k cf df =>
      have ha : a = c := Subtype.ext hs
      have hb : b = d := Subtype.ext ht
      cases ha
      cases hb
      have hk : h = k := Subtype.ext (Subtype.ext
        (NaturalLinearStateFamily.matrices_injective hH))
      cases hk
      rfl

/-- Recover the source coefficient condition from its original all-algebra reduct equality. -/
theorem source_fixedPolynomialReduct (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) :
    FixedPolynomialReduct D.sourceNames.val D.sourceRanks p.source.val D.data := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact (p.source.fixedPolynomialReduct_iff_actual_reduct
    D.sourceNames D.sourceRanks D.data).2 p.sourceFixed

/-- Recover the independent target coefficient condition from its actual reduct. -/
theorem target_fixedPolynomialReduct (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) :
    FixedPolynomialReduct D.targetNames.val D.targetRanks p.target.val D.data := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact (p.target.fixedPolynomialReduct_iff_actual_reduct
    D.targetNames D.targetRanks D.data).2 p.targetFixed

/-- The semantic source is an actual object of the original fixed-data category. -/
def sourceFixedModel (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D)
    (U : Type u) [CommRing U] [Algebra S U] :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    FixedModel (equationTheory E₀) D.sourceNames (D.data.toStructure U) := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact p.source.toFixedModel D.sourceNames D.sourceRanks D.data
    p.source_fixedPolynomialReduct U

/-- The independently chosen target gives the other original fixed-data object. -/
def targetFixedModel (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D)
    (U : Type u) [CommRing U] [Algebra S U] :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    FixedModel (equationTheory E₁) D.targetNames (D.data.toStructure U) := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact p.target.toFixedModel D.targetNames D.targetRanks D.data
    p.target_fixedPolynomialReduct U

/-- Forming the actual fixed object retains the complete original source model. -/
@[simp] theorem sourceFixedModel_model (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D)
    (U : Type u) [CommRing U] [Algebra S U] :
    (p.sourceFixedModel U).model = p.source.evaluate U := rfl

/-- Forming the target fixed object retains its complete independently supplied model. -/
@[simp] theorem targetFixedModel_model (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D)
    (U : Type u) [CommRing U] [Algebra S U] :
    (p.targetFixedModel U).model = p.target.evaluate U := rfl

end MovingSemanticPoint
end SHIGURE.PolynomialRealizations
