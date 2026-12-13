import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels

/-! # Primitive coefficient readout in actual structures and models

These APIs connect generic extraction to the original typed total operations
and quantities. Equality is tested on every coefficient algebra, including the
generic polynomial algebra. No finiteness condition on primitive symbols or
nonzero condition on the coefficient ring is used.

## Implementation notes

The actual Part I structure has a dependent carrier field. Private heterogeneous
projection lemmas let equality of actual structures recover the primitive maps,
without adding a second representation of the semantic object.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  {rank : sig.SortType → ℕ}

/-- Generic extraction distinguishes independent structures primitive by primitive. -/
theorem NaturalStructure.eq_iff_coefficients_eq (A B : NaturalStructure R sig rank) :
    A = B ↔
      (∀ f j, A.coefficients.total f j = B.coefficients.total f j) ∧
      (∀ q j, A.coefficients.quantity q j = B.coefficients.quantity q j) := by
  constructor
  · intro h
    subst B
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨ht, hq⟩
    have hc : A.coefficients = B.coefficients :=
      CoefficientStructure.ext (funext fun f => funext (ht f))
        (funext fun q => funext (hq q))
    calc
      A = A.coefficients.toNatural := A.toNatural_coefficients.symm
      _ = B.coefficients.toNatural := congrArg CoefficientStructure.toNatural hc
      _ = B := B.toNatural_coefficients

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- Typed total-operation coordinates evaluate their extracted primitive polynomials. -/
theorem NaturalStructure.toStructure_total_aeval (A : NaturalStructure R sig rank)
    (S : Type u) [CommRing S] [Algebra R S] (f : sig.Total)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.totalArity f).inputs)
    (j : Fin (rank (sig.totalArity f).output)) :
    (A.toStructure S).total f xs j =
      aeval (assignmentCoordinatesEquiv rank S _ xs) (A.coefficients.total f j) :=
  (evaluate_extract_apply (A.total f) S
    (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩).symm

/-- Typed quantity coordinates evaluate the independently extracted quantity polynomials. -/
theorem NaturalStructure.toStructure_quantity_aeval (A : NaturalStructure R sig rank)
    (S : Type u) [CommRing S] [Algebra R S] (q : sig.Quantity)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.quantityArity q).inputs)
    (j : Fin (rank (sig.quantityArity q).output)) :
    (A.toStructure S).quantity q xs j =
      aeval (assignmentCoordinatesEquiv rank S _ xs) (A.coefficients.quantity q j) :=
  (evaluate_extract_apply (A.quantity q) S
    (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩).symm

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- Equality of evaluated structures transports their dependent total maps for the coefficient
recovery in Proposition 7.9(1). -/
private theorem structure_total_heq {A B : Structure sig} (h : A = B) :
    HEq A.total B.total := by
  cases h
  rfl

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- Extract equality of the dependent quantity maps from equality of structures to recover quantity
coefficients in Proposition 7.9(1). -/
private theorem structure_quantity_heq {A B : Structure sig} (h : A = B) :
    HEq A.quantity B.quantity := by
  cases h
  rfl

/-- Actual structures on all algebras jointly determine the independent natural primitives. -/
theorem NaturalStructure.eq_of_toStructure_eq (A B : NaturalStructure R sig rank)
    (same : ∀ (S : Type u) [CommRing S] [Algebra R S], A.toStructure S = B.toStructure S) :
    A = B := by
  apply NaturalStructure.ext
  · funext f
    apply NaturalMap.ext
    intro S inst alg
    funext x ⟨j⟩
    have ht := eq_of_heq
      (structure_total_heq (A := A.toStructure S) (B := B.toStructure S) (same S))
    have value := congrArg
      (fun op => op f ((assignmentCoordinatesEquiv rank S _).symm x) j) ht
    simpa only [NaturalStructure.toStructure_total, Equiv.apply_symm_apply] using value
  · funext q
    apply NaturalMap.ext
    intro S inst alg
    funext x ⟨j⟩
    have hq := eq_of_heq
      (structure_quantity_heq (A := A.toStructure S) (B := B.toStructure S) (same S))
    have value := congrArg
      (fun op => op q ((assignmentCoordinatesEquiv rank S _).symm x) j) hq
    simpa only [NaturalStructure.toStructure_quantity, Equiv.apply_symm_apply] using value

/-- The all-algebra interpretation is faithful on semantic structures, not merely base points. -/
theorem NaturalStructure.eq_iff_toStructure_eq (A B : NaturalStructure R sig rank) :
    A = B ↔ ∀ (S : Type u) [CommRing S] [Algebra R S], A.toStructure S = B.toStructure S := by
  constructor
  · intro h S inst alg
    exact congrArg (fun C : NaturalStructure R sig rank => C.toStructure S) h
  · exact NaturalStructure.eq_of_toStructure_eq A B

namespace NaturalModel

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {modelRank : T.signature.SortType → ℕ}

/-- The actual model keeps the specified finite free carrier, in every rank including zero. -/
theorem evaluate_carrier (A : NaturalModel R T modelRank)
    (S : Type u) [CommRing S] [Algebra R S] (s : T.signature.SortType) :
    (A.evaluate S).obj.carrier s = (Fin (modelRank s) → S) := rfl

/-- Coefficient-algebra identities induce identity arrows in the actual model category. -/
@[simp] theorem map_id (A : NaturalModel R T modelRank)
    (S : Type u) [CommRing S] [Algebra R S] :
    A.map (AlgHom.id R S) = 𝟙 (A.evaluate S) := by
  apply Model.hom_ext
  intro s x
  funext j
  rfl

/-- Coefficient-algebra composition agrees with composition of actual model arrows. -/
theorem map_comp (A : NaturalModel R T modelRank) {S U V : Type u}
    [CommRing S] [CommRing U] [CommRing V]
    [Algebra R S] [Algebra R U] [Algebra R V]
    (f : S →ₐ[R] U) (g : U →ₐ[R] V) :
    A.map (g.comp f) = A.map f ≫ A.map g := by
  apply Model.hom_ext
  intro s x
  funext j
  rfl

end NaturalModel

end SHIGURE.PolynomialRealizations
