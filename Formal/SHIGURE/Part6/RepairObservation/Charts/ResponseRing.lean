import Formal.SHIGURE.Part6.RepairObservation.Charts.Responses

/-! # The consistency and correctability subschemes of responses

## Implementation notes

The coordinate rings are quotients by the actual residual equations.
Their ring maps classify responses after arbitrary scalar extension. In
particular the formulas give a representative and correction at the universal
response on the second quotient. This argument uses no inference from
residue-field solvability to solvability over the original base.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix MvPolynomial

/-- A coefficient map factors uniquely through the affine scheme of the
specified equations exactly when it annihilates each equation. -/
theorem factors_equations {Y : Type*} {S : Type*} [CommRing S] {T : Type*} [CommRing T]
    (e : Y → S) (ψ : S →+* T) :
    (∃! χ : S ⧸ Ideal.span (Set.range e) →+* T,
      χ.comp (Ideal.Quotient.mk _) = ψ) ↔ ψ ∘ e = 0 := by
  constructor
  · rintro ⟨χ, rfl, _⟩
    funext i
    change χ (Ideal.Quotient.mk _ (e i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)), map_zero]
  · intro h
    have he : Ideal.span (Set.range e) ≤ RingHom.ker ψ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.mpr (congrFun h i)
    refine ⟨Ideal.Quotient.lift _ ψ (fun _ hx => RingHom.mem_ker.mp (he hx)), rfl, ?_⟩
    intro χ hχ
    exact Ideal.Quotient.ringHom_ext hχ

namespace Equations.Pivots

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {E : Equations R I N P H J} {t : PrimeSpectrum R}
  [Fintype N] [Fintype H] (p : E.Pivots t) (φ : R →+* S) [DecidableEq N]

/-- The affine coordinate ring of consistent responses on this chart. -/
abbrev ResponseRing := MvPolynomial J S ⧸ Ideal.span (Set.range (p.inputPolys φ))

/-- The correctability subscheme imposes the response equations and
the additional residual equations of the differential. -/
def allPolys [DecidableEq H] : (I ⊕ J) ⊕ P → MvPolynomial J S :=
  Sum.elim (p.inputPolys φ) (p.repairPolys φ)

/-- The affine coordinate ring where the representative is correctable. -/
abbrev CorrectableRing [DecidableEq H] :=
  MvPolynomial J S ⧸ Ideal.span (Set.range (p.allPolys φ))

variable {T : Type*} [CommRing T]

/-- A ring-valued response lies on the first subscheme exactly when the
specified response can be produced by an actual input. -/
theorem response_iff (h : Realizes p.conditions t φ) (ψ : S →+* T) (y : J → T) :
    (∃! χ : p.ResponseRing φ →+* T, χ.comp (Ideal.Quotient.mk _) = eval₂Hom ψ y) ↔
      ∃ v, (E.map (ψ.comp φ)).L *ᵥ v = (E.map (ψ.comp φ)).s ∧
        (E.map (ψ.comp φ)).O *ᵥ v = y := by
  refine (factors_equations (p.inputPolys φ) (eval₂Hom ψ y)).trans ?_
  rw [p.eval_inputPolys φ h ψ y]
  exact p.consistent_iff _ (h.map ψ) y

variable [DecidableEq H]

/-- The additional equations over the second subscheme say exactly that
the regular representative admits a correction. -/
theorem correctable_iff (h : Realizes p.conditions t φ) (ψ : S →+* T) (y : J → T) :
    (∃! χ : p.CorrectableRing φ →+* T, χ.comp (Ideal.Quotient.mk _) = eval₂Hom ψ y) ↔
      (∃ v, (E.map (ψ.comp φ)).L *ᵥ v = (E.map (ψ.comp φ)).s ∧
        (E.map (ψ.comp φ)).O *ᵥ v = y) ∧
      ∃ d, (E.map (ψ.comp φ)).D *ᵥ d = p.rhs (ψ.comp φ) y := by
  refine (factors_equations (p.allPolys φ) (eval₂Hom ψ y)).trans ?_
  have e : eval₂Hom ψ y ∘ p.allPolys φ = 0 ↔
      eval₂Hom ψ y ∘ p.inputPolys φ = 0 ∧ eval₂Hom ψ y ∘ p.repairPolys φ = 0 := by
    constructor
    · intro hq
      exact ⟨funext (fun i => congrFun hq (Sum.inl i)), funext (fun j => congrFun hq (Sum.inr j))⟩
    · rintro ⟨hi, hd⟩
      funext i
      cases i with
      | inl i => exact congrFun hi i
      | inr j => exact congrFun hd j
  rw [e, p.eval_inputPolys φ h ψ y, p.eval_repairPolys φ h ψ y]
  exact and_congr (p.consistent_iff _ (h.map ψ) y)
    (p.correctionBlock.residual_zero_iff _ (p.differential_chart _ (h.map ψ)) _)

/-- The universal response on the second subscheme carries the actual
regular input and correction supplied by Proposition 21.13. -/
theorem universal_solution (h : Realizes p.conditions t φ) :
    let q : MvPolynomial J S →+* p.CorrectableRing φ := Ideal.Quotient.mk _
    let ψ := q.comp C
    let y := q ∘ X
    let A := E.map (ψ.comp φ)
    let v := p.representative (ψ.comp φ) y
    A.L *ᵥ v = A.s ∧ A.O *ᵥ v = y ∧
      A.D *ᵥ p.correction (ψ.comp φ) y = A.b + A.B *ᵥ v := by
  let q : MvPolynomial J S →+* p.CorrectableRing φ := Ideal.Quotient.mk _
  let ψ := q.comp C
  let y := q ∘ X
  have he : eval₂Hom ψ y = q := MvPolynomial.ringHom_ext
    (fun s => eval₂Hom_C ψ y s) (fun j => eval₂Hom_X' ψ y j)
  have hw : ∃! χ : p.CorrectableRing φ →+* p.CorrectableRing φ,
      χ.comp q = eval₂Hom ψ y := by
    refine ⟨RingHom.id _, he.symm, ?_⟩
    intro χ hχ
    exact Ideal.Quotient.ringHom_ext (hχ.trans he)
  obtain ⟨hv, hd⟩ := (p.correctable_iff φ h ψ y).mp hw
  obtain ⟨hl, ho⟩ := p.representative_spec _ (h.map ψ) y hv
  exact ⟨hl, ho, (p.correction_iff _ (h.map ψ) y).mpr hd⟩

end Equations.Pivots

end SHIGURE.RepairCharts
