import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticResidual
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport

/-! # Coefficient change for Chapter 6 Laws on free charts

In Proposition 7.9(4) the scalar map of the terms changes along with the
primitive operations. Restricting the test algebras gives the same term maps,
so extraction transports every residual coefficient along any ring map.
The last two lemmas specialize the equations of Proposition 7.9(1) at a
point over the ground ring, keeping the target algebra's own scalar map.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.NaturalStructure

open RealizationFamilies MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}
  {Γ : List sig.SortType} {s : sig.SortType}
  (A : NaturalStructure R sig rank) (c : k →+* R) (f : R →+* S)

/-- On each restricted test algebra, scalar multiplication in the original
term uses the composite scalar map, just as the primitive operations do. -/
theorem arithmeticTermMap_baseChange (p : PolynomialTerm k sig Γ s) :
    (A.baseChange f).arithmeticTermMap (f.comp c) p =
      restrictNaturalMap f (A.arithmeticTermMap c p) := by
  apply NaturalMap.ext
  intro T inst alg
  rfl

/-- Generic extraction turns restriction of Chapter 6 terms into coefficient
change for each coordinate, including terms with nonlinear primitives. -/
theorem extract_arithmeticTermMap_baseChange (p : PolynomialTerm k sig Γ s)
    (j : Fin (rank s)) :
    extract ((A.baseChange f).arithmeticTermMap (f.comp c) p) ⟨j⟩ =
      MvPolynomial.map f (extract (A.arithmeticTermMap c p) ⟨j⟩) := by
  rw [A.arithmeticTermMap_baseChange c f p]
  exact congrFun (extract_restrictNaturalMap f (A.arithmeticTermMap c p)) ⟨j⟩

/-- Proposition 7.9(4) on free charts. The residual of the transported
structure is the image of the original polynomial under any ring map. -/
theorem arithmeticResidual_baseChange (L : PolynomialLaw k sig Γ s) (j : Fin (rank s)) :
    (A.baseChange f).arithmeticResidual (f.comp c) L j =
      MvPolynomial.map f (A.arithmeticResidual c L j) := by
  simp only [arithmeticResidual, extract_arithmeticTermMap_baseChange, map_sub]

/-- The coefficient equations of Proposition 7.9(1) transform individually,
even when specialization shrinks the support of the residual. -/
theorem arithmeticResidual_coeff_baseChange (L : PolynomialLaw k sig Γ s) (j : Fin (rank s))
    (m : InputCoordinate rank Γ →₀ ℕ) :
    coeff m ((A.baseChange f).arithmeticResidual (f.comp c) L j) =
      f (coeff m (A.arithmeticResidual c L j)) := by
  rw [arithmeticResidual_baseChange, coeff_map]

/-- Proposition 7.9(4) preserves satisfaction on every target algebra by
restricting that algebra along the coefficient map. -/
theorem satisfiesLaw_baseChange (L : PolynomialLaw k sig Γ s) (h : A.satisfiesLaw c L) :
    (A.baseChange f).satisfiesLaw (f.comp c) L := by
  intro T _ _
  letI : Algebra R T := Algebra.compHom T f
  exact h T

/-- Specializing the mapped residual at a test assignment gives the actual
difference of the two transported term values over that algebra. -/
theorem arithmeticResidual_map_aeval (L : PolynomialLaw k sig Γ s)
    (T : Type u) [CommRing T] [Algebra S T]
    (x : Assignment (fun t => Fin (rank t) → T) Γ) (j : Fin (rank s)) :
    aeval (assignmentCoordinatesEquiv rank T Γ x)
      (MvPolynomial.map f (A.arithmeticResidual c L j)) =
      ((A.baseChange f).arithmetic (f.comp c) T).value x L.left j -
      ((A.baseChange f).arithmetic (f.comp c) T).value x L.right j := by
  rw [← A.arithmeticResidual_baseChange c f L j]
  simp only [arithmeticResidual, map_sub, arithmeticTerm_aeval]

variable [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S)

/-- At a point of the ambient coefficient algebra, the image of an equation
is the corresponding coefficient computed with the target scalar map. -/
theorem arithmeticResidual_coeff_specialize (L : PolynomialLaw k sig Γ s) (j : Fin (rank s))
    (m : InputCoordinate rank Γ →₀ ℕ) :
    φ (coeff m (A.arithmeticResidual (algebraMap k R) L j)) =
      coeff m ((A.baseChange φ.toRingHom).arithmeticResidual (algebraMap k S) L j) := by
  have h := A.arithmeticResidual_coeff_baseChange (algebraMap k R) φ.toRingHom L j m
  have hc : φ.toRingHom.comp (algebraMap k R) = algebraMap k S := φ.comp_algebraMap
  rw [hc] at h
  exact h.symm

/-- Proposition 7.9(1) for one free-chart Law. A point kills all its equations
exactly when the specialized operations satisfy the Law on every test algebra. -/
theorem arithmeticResidual_coeff_specialize_zero_iff (L : PolynomialLaw k sig Γ s) :
    (∀ j m, φ (coeff m (A.arithmeticResidual (algebraMap k R) L j)) = 0) ↔
      (A.baseChange φ.toRingHom).satisfiesLaw (algebraMap k S) L := by
  rw [satisfiesLaw_iff_coeff_zero]
  simp only [arithmeticResidual_coeff_specialize]

end SHIGURE.PolynomialRealizations.NaturalStructure
