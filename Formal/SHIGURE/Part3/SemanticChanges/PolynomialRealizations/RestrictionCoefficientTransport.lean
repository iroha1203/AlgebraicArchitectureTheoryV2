import Formal.SHIGURE.Part1.NameOnlyComposition
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedPolynomialReducts
import Formal.SHIGURE.Part1.CompositionComparison

/-! # Restriction and arbitrary coefficient change

For the fixed reduct in Proposition 7.9, changing coefficients restricts
independent natural families to coefficient algebras. This commutes with
actual typed-name restriction and exact shared-rank transport. Consequently
every fixed primitive residual is mapped by `MvPolynomial.map`, and its
vanishing is preserved by every ring homomorphism.
-/

universe u

noncomputable section

namespace SHIGURE

namespace PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R R' : Type u} [CommRing R] [CommRing R'] {S T : Signature.{u}}
  [IsEmpty T.Rel] [IsEmpty T.Partial] {rank : T.SortType → ℕ}

/-- The actual closed-signature reduct along identity names keeps every
carrier and primitive, by identity transport of the full argument tuple.
The empty-family hypotheses retain the existing API signature; the general
Part I theorem does not need them. -/
theorem SignatureNames_restrict_identity {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] (A : Structure sig) :
    (SignatureNames.identity sig).restrict A = A :=
  SignatureNames.restrict_identity A

omit [IsEmpty T.Rel] [IsEmpty T.Partial] in
/-- The actual closed-signature reduct preserves composition of typed names,
including all arity casts and repeated input positions.
The source empty-family hypotheses retain the existing API signature; the
general Part I theorem does not need them. -/
theorem SignatureNames_restrict_comp {U : Signature.{u}}
    [IsEmpty S.Rel] [IsEmpty S.Partial]
    (f : SignatureNames S T) (g : SignatureNames T U) (A : Structure U) :
    f.restrict (g.restrict A) = (g.comp f).restrict A :=
  (SignatureNames.restrict_comp g f A).symm

/-- Natural restriction preserves identity names on the independent families. -/
theorem NaturalStructure.restrict_identity (A : NaturalStructure R T rank) :
    A.restrict (SignatureNames.identity T) = A := by
  apply (NaturalStructure.eq_iff_toStructure_eq _ _).mpr
  intro U inst alg
  rw [NaturalStructure.toStructure_restrict, SignatureNames_restrict_identity]

/-- Natural restriction preserves composite names using the definitionally
identical composite rank family. -/
theorem NaturalStructure.restrict_comp {U : Signature.{u}}
    [IsEmpty S.Rel] [IsEmpty S.Partial] [IsEmpty U.Rel] [IsEmpty U.Partial]
    {r : U.SortType → ℕ} (A : NaturalStructure R U r)
    (f : SignatureNames S T) (g : SignatureNames T U) :
    (A.restrict g).restrict f = A.restrict (g.comp f) := by
  apply (NaturalStructure.eq_iff_toStructure_eq _ _).mpr
  intro V inst alg
  rw [NaturalStructure.toStructure_restrict, NaturalStructure.toStructure_restrict,
    NaturalStructure.toStructure_restrict, SignatureNames_restrict_comp]

/-- API for actual restriction: scalar restriction of the original semantic
families commutes with restriction to the selected typed primitive names. -/
theorem NaturalStructure.restrict_baseChange (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (f : R →+* R') :
    (A.restrict names).baseChange f = (A.baseChange f).restrict names := by
  apply NaturalStructure.ext
  · funext op
    apply NaturalMap.ext
    intro U inst alg
    funext x j
    rfl
  · funext q
    apply NaturalMap.ext
    intro U inst alg
    funext x j
    rfl

/-- Generic extraction transports the coefficients of the actual named reduct. -/
theorem NaturalStructure.coefficients_restrict_baseChange (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (f : R →+* R') :
    ((A.baseChange f).restrict names).coefficients = (A.restrict names).coefficients.map f := by
  rw [← NaturalStructure.restrict_baseChange, NaturalStructure.coefficients_baseChange]

variable {fixedRank : S.SortType → ℕ}
  (names : SignatureNames S T) (same : ∀ s, rank (names.onSort s) = fixedRank s)
  (A : NaturalStructure R T rank) (D : NaturalStructure R S fixedRank)

/-- The normalized reduct uses the identical full rank-family equality before
and after arbitrary coefficient change. -/
theorem NaturalStructure.restrict_changeRank_baseChange (f : R →+* R') :
    ((A.restrict names).changeRank (funext same)).baseChange f =
      ((A.baseChange f).restrict names).changeRank (funext same) := by
  rw [NaturalStructure.changeRank_baseChange, NaturalStructure.restrict_baseChange]

/-- Every total fixed-data polynomial is transported by the coefficient map;
the original typed input positions and fixed output coordinate are unchanged. -/
theorem fixedTotalResidual_baseChange (f : R →+* R') (op : S.Total)
    (j : Fin (fixedRank (S.totalArity op).output)) :
    fixedTotalResidual names same (A.baseChange f) (D.baseChange f) op j =
      MvPolynomial.map f (fixedTotalResidual names same A D op j) := by
  rw [fixedTotalResidual, ← NaturalStructure.restrict_changeRank_baseChange (same := same),
    NaturalStructure.coefficients_baseChange, NaturalStructure.coefficients_baseChange]
  exact (map_sub (MvPolynomial.map f) _ _).symm

/-- Every quantity fixed-data residual has the same arbitrary coefficient
transport, with its full typed arity retained. -/
theorem fixedQuantityResidual_baseChange (f : R →+* R') (q : S.Quantity)
    (j : Fin (fixedRank (S.quantityArity q).output)) :
    fixedQuantityResidual names same (A.baseChange f) (D.baseChange f) q j =
      MvPolynomial.map f (fixedQuantityResidual names same A D q j) := by
  rw [fixedQuantityResidual, ← NaturalStructure.restrict_changeRank_baseChange (same := same),
    NaturalStructure.coefficients_baseChange, NaturalStructure.coefficients_baseChange]
  exact (map_sub (MvPolynomial.map f) _ _).symm

/-- Each total residual coefficient is the image of its original coefficient. -/
theorem fixedTotalResidual_coeff_baseChange (f : R →+* R') (op : S.Total)
    (j : Fin (fixedRank (S.totalArity op).output))
    (ν : InputCoordinate fixedRank (S.totalArity op).inputs →₀ ℕ) :
    coeff ν (fixedTotalResidual names same (A.baseChange f) (D.baseChange f) op j) =
      f (coeff ν (fixedTotalResidual names same A D op j)) := by
  rw [fixedTotalResidual_baseChange, coeff_map]

/-- Each quantity residual coefficient is the image of its original coefficient. -/
theorem fixedQuantityResidual_coeff_baseChange (f : R →+* R') (q : S.Quantity)
    (j : Fin (fixedRank (S.quantityArity q).output))
    (ν : InputCoordinate fixedRank (S.quantityArity q).inputs →₀ ℕ) :
    coeff ν (fixedQuantityResidual names same (A.baseChange f) (D.baseChange f) q j) =
      f (coeff ν (fixedQuantityResidual names same A D q j)) := by
  rw [fixedQuantityResidual_baseChange, coeff_map]

/-- Proposition 7.9 API: every ring homomorphism preserves the vanishing of
all actual fixed-reduct coefficients, including noninjective coefficient maps. -/
theorem FixedPolynomialReduct.baseChange (h : FixedPolynomialReduct names same A D)
    (f : R →+* R') :
    FixedPolynomialReduct names same (A.baseChange f) (D.baseChange f) := by
  constructor
  · intro op j ν
    rw [fixedTotalResidual_coeff_baseChange, h.1 op j ν, map_zero]
  · intro q j ν
    rw [fixedQuantityResidual_coeff_baseChange, h.2 q j ν, map_zero]

end PolynomialRealizations
end SHIGURE
