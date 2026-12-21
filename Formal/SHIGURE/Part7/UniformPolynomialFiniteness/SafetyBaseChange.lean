import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyQuotients

/-! # Arbitrary base change of the safety equations

## Implementation notes

The coordinate ring after coefficient change is characterized by a pushout.
Its universal property is proved in two steps, adjoining the variables and then
imposing the equations. Since both steps use homomorphisms out of the proposed
pushout, the coefficient map may have a kernel and need not be flat.
-/

namespace SHIGURE.PolynomialDynamics

open MvPolynomial

noncomputable section

variable {A B R S T σ : Type*} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [CommRing T]

section Quotient

variable (f : A →+* B) (I : Ideal A) (J : Ideal B) (h : Ideal.map f I = J)

/-- Pass to the quotient by the extended equations along the given homomorphism. -/
def quotientChange : A ⧸ I →+* B ⧸ J :=
  Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le)

/-- Passing to the new quotient commutes with specializing representatives. -/
theorem quotientChange_comp_mk :
    (quotientChange f I J h).comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp f :=
  Ideal.quotientMap_comp_mk _

/-- Extension of equations along any ring map gives a pushout of quotient maps.
This also computes scheme-theoretic inverse images in Theorem 24.4(4). -/
theorem quotient_pushout (r : A ⧸ I →+* T) (s : B →+* T)
    (e : r.comp (Ideal.Quotient.mk I) = s.comp f) :
    ∃! t : B ⧸ J →+* T, t.comp (quotientChange f I J h) = r ∧
      t.comp (Ideal.Quotient.mk J) = s := by
  have hJ : J ≤ RingHom.ker s := by
    rw [← h, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← e]
    exact (quotient_factor_iff _ _).mp
      ⟨r, rfl, fun _ ht => Ideal.Quotient.ringHom_ext ht⟩
  obtain ⟨t, ht, hu⟩ := (quotient_factor_iff _ _).mpr hJ
  refine ⟨t, ⟨Ideal.Quotient.ringHom_ext ?_, ht⟩, fun u he => hu u he.2⟩
  rw [RingHom.comp_assoc, quotientChange_comp_mk, ← RingHom.comp_assoc, ht, e]

end Quotient

section Coefficients

variable (φ : R →+* S)

/-- Extending the coefficient ring of a polynomial ring has the pushout property. -/
theorem polynomial_pushout (v : MvPolynomial σ R →+* T) (u : S →+* T)
    (e : v.comp C = u.comp φ) :
    ∃! p : MvPolynomial σ S →+* T, p.comp (MvPolynomial.map φ) = v ∧ p.comp C = u := by
  refine ⟨eval₂Hom u (fun i => v (X i)), ⟨?_, RingHom.ext (eval₂Hom_C _ _)⟩, ?_⟩
  · apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, map_C, eval₂Hom_C]
      exact RingHom.congr_fun e.symm r
    · intro i
      rw [RingHom.comp_apply, map_X, eval₂Hom_X']
  · rintro p ⟨hp, hC⟩
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [eval₂Hom_C]
      exact RingHom.congr_fun hC r
    · intro i
      have hx := RingHom.congr_fun hp (X i)
      rw [RingHom.comp_apply, map_X] at hx
      rw [eval₂Hom_X', hx]

/-- The structural map to the coefficient scheme comes from the classes of constants. -/
def stateBase (I : Ideal (MvPolynomial σ R)) : R →+* MvPolynomial σ R ⧸ I :=
  (Ideal.Quotient.mk I).comp C

variable (I : Ideal (MvPolynomial σ R)) (J : Ideal (MvPolynomial σ S))
  (h : Ideal.map (MvPolynomial.map φ) I = J)

/-- The map on quotient coordinates lies over the prescribed coefficient change. -/
theorem quotientChange_comp_stateBase :
    (quotientChange (MvPolynomial.map φ) I J h).comp (stateBase I) =
      (stateBase J).comp φ := by
  rw [stateBase, ← RingHom.comp_assoc, quotientChange_comp_mk]
  exact RingHom.ext fun r => congrArg (Ideal.Quotient.mk J) (map_C φ r)

/-- Theorem 24.4(3). Pasting the two pushout properties computes the base change
of a closed subscheme of affine space directly over the coefficient scheme. -/
theorem state_pushout (r : MvPolynomial σ R ⧸ I →+* T) (s : S →+* T)
    (e : r.comp (stateBase I) = s.comp φ) :
    ∃! t : MvPolynomial σ S ⧸ J →+* T,
      t.comp (quotientChange (MvPolynomial.map φ) I J h) = r ∧ t.comp (stateBase J) = s := by
  obtain ⟨p, ⟨hp, hC⟩, hp'⟩ :=
    polynomial_pushout φ (r.comp (Ideal.Quotient.mk I)) s e
  obtain ⟨t, ⟨ht, hm⟩, ht'⟩ := quotient_pushout _ I J h r p hp.symm
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · rw [stateBase, ← RingHom.comp_assoc, hm, hC]
  · rintro u ⟨hu, hs⟩
    refine ht' u ⟨hu, hp' _ ⟨?_, hs⟩⟩
    rw [RingHom.comp_assoc, ← quotientChange_comp_mk _ _ _ h, ← RingHom.comp_assoc, hu]

/-- The operation on an invariant quotient specializes to the operation on the
new quotient, including when specialization introduces nilpotent elements. -/
theorem quotientChange_comp_quotientPull {m : ℕ} (op : Fin m → σ → MvPolynomial σ R)
    (j : Fin m) (hI : Ideal.map (pull op j) I ≤ I)
    (hJ : Ideal.map (pull (fun i r => MvPolynomial.map φ (op i r)) j) J ≤ J) :
    (quotientChange (MvPolynomial.map φ) I J h).comp (quotientPull op I j hI).toRingHom =
      (quotientPull (fun i r => MvPolynomial.map φ (op i r)) J j hJ).toRingHom.comp
        (quotientChange (MvPolynomial.map φ) I J h) := by
  apply Ideal.Quotient.ringHom_ext
  rw [RingHom.comp_assoc, quotientPull_comp_mk, ← RingHom.comp_assoc,
    quotientChange_comp_mk, RingHom.comp_assoc (Ideal.Quotient.mk I),
    quotientChange_comp_mk, ← RingHom.comp_assoc, quotientPull_comp_mk]
  exact RingHom.ext fun p => congrArg (Ideal.Quotient.mk J) (map_pull op φ j p)

end Coefficients

end

end SHIGURE.PolynomialDynamics
