import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialBounds

/-! # Restricting free polynomial tables along typed declaration names

## Implementation notes

Retaining each declaration moves its inputs by the actual position
equivalence of Proposition 7.9(4). This keeps repeated input sorts distinct.
The result on polynomials is the corresponding renaming, which also
preserves degree bounds. We use these typed formulas before imposing the
selected Laws and before constructing the restriction functor on models.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial.Primitives

open PolynomialRealizations MvPolynomial

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {σ τ υ : Signature.{u}}
  [IsEmpty τ.Rel] [IsEmpty τ.Partial] {rank : τ.SortType → ℕ}

/-- Retain the named declarations, retyping each input position and each output index. -/
def restrict (G : Primitives R τ rank) (names : SignatureNames σ τ) :
    Primitives R σ (rank ∘ names.onSort) :=
  read (G.assemble.restrict names)

/-- A retained operation is evaluated at the original input slots in their original order. -/
theorem restrict_total_app (G : Primitives R τ rank) (names : SignatureNames σ τ)
    (A : Type u) [CommRing A] [Algebra R A] (f : σ.Total)
    (x : InputCoordinate (rank ∘ names.onSort) (σ.totalArity f).inputs → A)
    (j : Fin (rank (names.onSort (σ.totalArity f).output))) :
    ((G.restrict names).total f).app A x ⟨j⟩ =
      (G.total (names.onTotal f)).app A (x ∘ (totalRestrictionInputEquiv names rank f).symm)
        ⟨Fin.cast (congrArg rank (congrArg Arity.output (names.totalArity f))) j⟩ := by
  rw [restrict, read_total, Graph.app_read]
  exact G.assemble.restrict_total_app names A f x j

/-- A retained quantity is likewise evaluated with its own original input profile. -/
theorem restrict_quantity_app (G : Primitives R τ rank) (names : SignatureNames σ τ)
    (A : Type u) [CommRing A] [Algebra R A] (q : σ.Quantity)
    (x : InputCoordinate (rank ∘ names.onSort) (σ.quantityArity q).inputs → A)
    (j : Fin (rank (names.onSort (σ.quantityArity q).output))) :
    ((G.restrict names).quantity q).app A x ⟨j⟩ =
      (G.quantity (names.onQuantity q)).app A
        (x ∘ (quantityRestrictionInputEquiv names rank q).symm)
        ⟨Fin.cast (congrArg rank (congrArg Arity.output (names.quantityArity q))) j⟩ := by
  rw [restrict, read_quantity, Graph.app_read]
  exact G.assemble.restrict_quantity_app names A q x j

/-- Reconstruction of the retained natural maps agrees with restriction in Part 3. -/
theorem assemble_restrict (G : Primitives R τ rank) (names : SignatureNames σ τ) :
    (G.restrict names).assemble = G.assemble.restrict names :=
  assemble_read _

/-- The operation polynomial is renamed from the full declaration to the retained one. -/
theorem restrict_total_polynomial (G : Primitives R τ rank) (names : SignatureNames σ τ)
    (f : σ.Total) (j : Fin (rank (names.onSort (σ.totalArity f).output))) :
    ((G.restrict names).total f).polynomial ⟨j⟩ =
      rename (totalRestrictionInputEquiv names rank f).symm
        ((G.total (names.onTotal f)).polynomial
          ⟨Fin.cast (congrArg rank (congrArg Arity.output (names.totalArity f))) j⟩) := by
  rw [← coefficients_total, assemble_restrict]
  exact G.assemble.coefficients_restrict_total names f j

/-- The quantity polynomial is renamed using the same typed convention. -/
theorem restrict_quantity_polynomial (G : Primitives R τ rank) (names : SignatureNames σ τ)
    (q : σ.Quantity) (j : Fin (rank (names.onSort (σ.quantityArity q).output))) :
    ((G.restrict names).quantity q).polynomial ⟨j⟩ =
      rename (quantityRestrictionInputEquiv names rank q).symm
        ((G.quantity (names.onQuantity q)).polynomial
          ⟨Fin.cast (congrArg rank (congrArg Arity.output (names.quantityArity q))) j⟩) := by
  rw [← coefficients_quantity, assemble_restrict]
  exact G.assemble.coefficients_restrict_quantity names q j

/-- Retained declarations inherit the original degree bounds. -/
theorem Bounded.restrict {G : Primitives R τ rank} {d : PrimitiveDegreeBounds τ}
    (h : G.Bounded d) (names : SignatureNames σ τ) :
    (G.restrict names).Bounded (d.restrict names) := by
  rw [bounded_iff, assemble_restrict]
  exact ((bounded_iff G d).mp h).restrict names

/-- Restricting a graph commutes with specialization along every coefficient map. -/
theorem restrict_change (G : Primitives R τ rank) (names : SignatureNames σ τ)
    (φ : R →+* S) : (G.restrict names).change φ = (G.change φ).restrict names := by
  rw [← read_change, assemble_restrict, NaturalStructure.restrict_baseChange,
    restrict, assemble_change]

/-- Unit comparison for retaining all primitive names. -/
theorem restrict_identity (G : Primitives R τ rank) :
    G.restrict (SignatureNames.identity τ) = G := by
  rw [restrict, NaturalStructure.restrict_identity, read_assemble]

/-- Composition comparison for successive selections, on the entire graph tables. -/
theorem restrict_comp [IsEmpty σ.Rel] [IsEmpty σ.Partial] [IsEmpty υ.Rel] [IsEmpty υ.Partial]
    (G : Primitives R τ rank) (f : SignatureNames υ σ) (g : SignatureNames σ τ) :
    (G.restrict g).restrict f = G.restrict (g.comp f) := by
  rw [restrict, assemble_restrict, NaturalStructure.restrict_comp]
  rfl

end

end SHIGURE.Reconstruction.Polynomial.Primitives
