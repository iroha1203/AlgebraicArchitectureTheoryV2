import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointMatrixCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointEvaluation

/-! # The same finite polynomial probes under restriction of declared coordinates -/

universe u u₁ u₂ u₃ u₄
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

variable {σ τ : Type u} {m : σ → ℕ} {n : τ → ℕ}
  (keep : τ → σ) (rank : ∀ t, n t = m (keep t))

/-- Forget the retained declaration witness on an individual matrix
coordinate, keeping the prescribed finite index. -/
def endpointProbeCoordinateForget :
    (Σ t, Fin (n t)) → Σ s, Fin (m s)
  | ⟨t, i⟩ => ⟨keep t, Fin.cast (rank t) i⟩

/-- Forget the retained declaration witness on a whole labelled vector. -/
def endpointProbeVectorForget (K : Type u) :
    (Σ t, Fin (n t) → K) → Σ s, Fin (m s) → K
  | ⟨t, x⟩ => ⟨keep t, cast (congrArg (fun r => Fin r → K) (rank t)) x⟩

variable (K : Type u) [CommRing K]

/-- The prescribed rank transport takes the same standard basis vector
to the standard basis vector at the transported coordinate. -/
private theorem endpointProbeBasis_cast {a b : ℕ} (h : a = b) (i : Fin a) :
    cast (congrArg (fun r => Fin r → K) h) (Pi.single i (1 : K)) =
      Pi.single (Fin.cast h i) 1 := by
  cases h
  rfl

/-- The basis of a retained coordinate is the original basis of that same
coordinate after forgetting the declaration witness. -/
theorem endpointProbeBasis_forget (p : Σ t, Fin (n t)) :
    endpointProbeVectorForget keep rank K (endpointProbeBasis K p) =
      endpointProbeBasis K (endpointProbeCoordinateForget keep rank p) := by
  rcases p with ⟨t, i⟩
  apply congrArg (fun x : Fin (m (keep t)) → K => (⟨keep t, x⟩ : Σ s, Fin (m s) → K))
  exact endpointProbeBasis_cast K (rank t) i

omit [CommRing K] in
/-- Applying the transported vector at the corresponding transported
coordinate is evaluation at the same original input. -/
private theorem endpointProbeCoordinate_cast {a b : ℕ} (h : a = b)
    (x : Fin a → K) (i : Fin a) :
    (cast (congrArg (fun r => Fin r → K) h) x) (Fin.cast h i) = x i := by
  cases h
  rfl

/-- Reading a retained coordinate before or after forgetting support has
the same value. Injectivity of retained sorts ensures that a different
sort stays different in the original diagram. -/
theorem endpointProbeCoordinate_forget (injective : Function.Injective keep)
    (p : Σ t, Fin (n t)) (x : Σ t, Fin (n t) → K) :
    endpointProbeCoordinate K (endpointProbeCoordinateForget keep rank p)
        (endpointProbeVectorForget keep rank K x) =
      endpointProbeCoordinate K p x := by
  classical
  rcases p with ⟨t, i⟩
  rcases x with ⟨s, x⟩
  by_cases same : s = t
  · subst s
    simpa only [endpointProbeCoordinate, endpointProbeCoordinateForget, endpointProbeVectorForget,
      dif_pos rfl, cast_eq] using endpointProbeCoordinate_cast K (rank t) x i
  · have different : keep s ≠ keep t := fun h => same (injective h)
    simp only [endpointProbeCoordinate, endpointProbeCoordinateForget, endpointProbeVectorForget,
      dif_neg same, dif_neg different]


end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

/-- An actual commuting state map on retained vectors also commutes in the
inverse direction, since both state maps are read from isomorphisms. -/
theorem endpointProbe_inverse_square {X X' : Type u₁} {Y Y' : Type u₂}
    (α : X ≃ Y) (α' : X' ≃ Y') (keepX : X' → X) (keepY : Y' → Y)
    (forward : ∀ x, keepY (α' x) = α (keepX x)) (y : Y') :
    keepX (α'.symm y) = α.symm (keepY y) := by
  apply α.injective
  rw [α.apply_symm_apply, ← forward, α'.apply_symm_apply]

/-- Coordinates of retained basis probes agree after restriction. The two
support equations identify the original input vector and the original output
coordinate for each retained slot. -/
theorem endpointProbeValues_retained
    {X X' : Type u₁} {Y Y' : Type u₂} {K : Type u}
    {σ σ' : Type u₃} {τ τ' : Type u₄}
    (α : X ≃ Y) (α' : X' ≃ Y') (keepX : X' → X) (keepY : Y' → Y)
    (forward : ∀ x, keepY (α' x) = α (keepX x))
    (slotF : σ' → σ) (slotR : τ' → τ)
    (f : σ → X × (Y → K)) (r : τ → Y × (X → K))
    (f' : σ' → X' × (Y' → K)) (r' : τ' → Y' × (X' → K))
    (keepF : ∀ i, (f (slotF i)).1 = keepX (f' i).1 ∧
      (f' i).2 = (f (slotF i)).2 ∘ keepY)
    (keepR : ∀ i, (r (slotR i)).1 = keepY (r' i).1 ∧
      (r' i).2 = (r (slotR i)).2 ∘ keepX) :
    endpointProbeValues α' f' r' =
      endpointProbeValues α f r ∘ Sum.map slotF slotR := by
  funext slot
  cases slot with
  | inl i =>
      change (f' i).2 (α' (f' i).1) = (f (slotF i)).2 (α (f (slotF i)).1)
      rw [(keepF i).1, (keepF i).2, Function.comp_apply, forward]
  | inr i =>
      change (r' i).2 (α'.symm (r' i).1) = (r (slotR i)).2 (α.symm (r (slotR i)).1)
      rw [(keepR i).1, (keepR i).2, Function.comp_apply,
        endpointProbe_inverse_square α α' keepX keepY forward]

/-- The retained polynomial specializes along the original chart algebra
map, and its variables evaluate at exactly the retained entries. -/
theorem eval₂_retained_polynomial
    {A A' K : Type u} [CommSemiring A] [CommSemiring A'] [CommSemiring K]
    {σ : Type u₁} {τ : Type u₂} (ξ : A' →+* A) (f : A →+* K)
    (slot : σ → τ) (old : τ → K) (retained : σ → K) (h : retained = old ∘ slot)
    (p : MvPolynomial σ A') :
    MvPolynomial.eval₂ (f.comp ξ) retained p =
      MvPolynomial.eval₂ f old (MvPolynomial.rename slot (MvPolynomial.map ξ p)) := by
  rw [MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, h]


end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
