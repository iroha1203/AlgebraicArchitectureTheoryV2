import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticBinding
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticNaturalTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationCoherence

/-! # Polynomial Laws under supported restriction and coefficient change

In Proposition 7.9(4) a retained Law is written over the smaller source
signature. The same representative supplies both translations in Construction
7.5. The generic residual on the restricted pullback comes from the original
target coefficients by reindexing the input positions and applying the ring
map. The degree test concerns primitive replacements, independently of the
degree of a Law using those primitives.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.NaturalModel

open RealizationFamilies MvPolynomial ConstrainedChanges.PolynomialNaturalMaps
open DeclarationContext SemanticChanges.SetTheory

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R']

section Interpretation

variable {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} (i : Interpretation S T)
  (A : NaturalModel R T rank) (c : k →+* R)
  {Γ : List S.signature.SortType} {s : S.signature.SortType}

/-- Generic-input API for Proposition 7.9(4). The ordered position equivalence
is available even for interpretations identifying two source sorts. -/
theorem extract_arithmeticTermMap_interpretation (p : PolynomialTerm k S.signature Γ s)
    (j : Fin (rank (i.onSort s))) :
    extract ((A.interpretationPullback i).val.arithmeticTermMap c p) ⟨j⟩ =
      rename (restrictionInputEquiv i.onSort rank Γ).symm
        (extract (A.val.arithmeticTermMap c (translateArithmetic i p)) ⟨j⟩) := by
  let U := MvPolynomial (InputCoordinate (rank ∘ i.onSort) Γ) R
  let xs := (assignmentCoordinatesEquiv (rank ∘ i.onSort) U Γ).symm X
  have h := A.val.arithmeticTerm_aeval c (translateArithmetic i p) U (xs.mapSorts i.onSort) j
  rw [assignmentCoordinatesEquiv_mapSorts] at h
  simp only [xs, Equiv.apply_symm_apply] at h
  exact (congrFun (A.arithmetic_interpretation i c U xs p) j).trans h.symm

/-- The two sides of a Definition 6.1 Law use the very same position rename
in the pullback, so it also transports the entire residual polynomial. -/
theorem arithmeticResidual_interpretation (L : PolynomialLaw k S.signature Γ s)
    (j : Fin (rank (i.onSort s))) :
    (A.interpretationPullback i).val.arithmeticResidual c L j =
      rename (restrictionInputEquiv i.onSort rank Γ).symm
        (A.val.arithmeticResidual c (translateArithmeticLaw i L) j) := by
  simp only [NaturalStructure.arithmeticResidual_eq_sub, extract_arithmeticTermMap_interpretation,
    translateArithmeticLaw_left, translateArithmeticLaw_right, map_sub]

end Interpretation

variable {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {I : Interpretation P.theory Q.theory}
  {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}
  (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
  (hU : U ≤ Ub) (hV : V ≤ Vb)
  {rank : (Selected.signature Vb).SortType → ℕ}
  (B : NaturalModel R (Selected.theory Vb) rank) (c : k →+* R) (b : R →+* R')
  {Γ : List (Selected.signature U).SortType} {s : (Selected.signature U).SortType}
  (L : PolynomialLaw k (Selected.signature U) Γ s)

/-- Proposition 7.9(4) on each actual residual. The supported square permits
computing the polynomial before changing coefficients, even for nonflat maps. -/
theorem arithmeticResidual_interpretation_context_baseChange
    (j : Fin (rank ((Selected.namesOfLE hV).onSort (small.restrictedInterpretation.onSort s)))) :
    (((B.baseChange b).interpretationPullback large.restrictedInterpretation).contextRestrict hU).val.arithmeticResidual
        (b.comp c) L j =
      MvPolynomial.map b
        (rename (restrictionInputEquiv small.restrictedInterpretation.onSort
          (rank ∘ (Selected.namesOfLE hV).onSort) Γ).symm
          ((B.contextRestrict hV).val.arithmeticResidual c
            (translateArithmeticLaw small.restrictedInterpretation L) j)) := by
  rw [B.interpretationPullback_contextRestrict_after_baseChange small large hU hV b,
    ← B.contextRestrict_baseChange hV b, interpretationPullback_baseChange, baseChange_val,
    NaturalStructure.arithmeticResidual_baseChange, arithmeticResidual_interpretation]
  rfl

/-- Proposition 7.9(4) for every retained Law. Only the original declaration
supports and inclusions of Construction 7.5 are needed for the two paths. -/
theorem satisfiesLaw_interpretation_context_baseChange_iff :
    (((B.baseChange b).interpretationPullback large.restrictedInterpretation).contextRestrict hU).val.satisfiesLaw
        (b.comp c) L ↔
      ((B.contextRestrict hV).baseChange b).val.satisfiesLaw (b.comp c)
        (translateArithmeticLaw small.restrictedInterpretation L) := by
  rw [B.interpretationPullback_contextRestrict_after_baseChange small large hU hV b,
    ← B.contextRestrict_baseChange hV b, satisfiesLaw_interpretation_iff]

/-- For the bounded subfamily of Proposition 7.9(4), the ambient translation
degree test suffices. Membership with the retained Law is then equivalent to
killing the translated residual coefficients, allowing degree drops under b. -/
theorem bounded_satisfiesLaw_interpretation_context_baseChange_iff
    (d : PrimitiveDegreeBounds (Selected.signature Ub))
    (bounded : TranslationDegreeAt large.restrictedInterpretation B d) :
    ((((B.baseChange b).interpretationPullback large.restrictedInterpretation).contextRestrict hU).val.HasDegreeBounds
        (d.restrict (Selected.namesOfLE hU)) ∧
      (((B.baseChange b).interpretationPullback large.restrictedInterpretation).contextRestrict hU).val.satisfiesLaw
        (b.comp c) L) ↔
      ∀ j m, b (coeff m ((B.contextRestrict hV).val.arithmeticResidual c
        (translateArithmeticLaw small.restrictedInterpretation L) j)) = 0 := by
  have hd := TranslationDegreeAt.contextRestrict small large hU hV B d bounded
  refine (and_iff_right ?_).trans ?_
  · rw [B.interpretationPullback_contextRestrict_after_baseChange small large hU hV b,
      ← B.contextRestrict_baseChange hV b]
    exact (((B.contextRestrict hV).baseChange b).interpretationPullback_hasDegreeBounds_iff
      small.restrictedInterpretation (d.restrict (Selected.namesOfLE hU))).2 (hd.baseChange b)
  · rw [B.satisfiesLaw_interpretation_context_baseChange_iff small large hU hV c b L,
      baseChange_val, NaturalStructure.satisfiesLaw_iff_coeff_zero]
    simp only [NaturalStructure.arithmeticResidual_coeff_baseChange]

end SHIGURE.PolynomialRealizations.NaturalModel
