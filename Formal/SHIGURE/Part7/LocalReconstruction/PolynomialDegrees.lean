import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialGraphs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricFreeNaturalMaps

/-! # Degree tests and intrinsic coefficients on free charts

## Implementation notes

The degree clause of Theorem 22.2a(3) is imposed directly as the vanishing
of high coefficients at the general tuple. This is a property of the observed
graph. No degree witness or list of representatives is part of its data.
The comparison with the actual symmetric coefficient module of Part 3 makes
the free calculation available on local frames.
-/

universe u v

namespace SHIGURE.Reconstruction.Polynomial.Graph

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps PolynomialRealizations

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {ι κ : Type v}

/-- Theorem 22.2a(3). Every monomial above the prescribed total degree has
zero coefficient in the graph reading at the general tuple. -/
def Bounded (G : Graph R ι κ) (d : ℕ) : Prop :=
  ∀ (j : κ) (e : ι →₀ ℕ), d < e.sum (fun _ a => a) → coeff e (G.polynomial j) = 0

/-- The singleton coefficient test is equivalent to mathlib's degree bound. -/
theorem bounded_iff (G : Graph R ι κ) (d : ℕ) :
    G.Bounded d ↔ ∀ j, (G.polynomial j).totalDegree ≤ d := by
  constructor
  · intro h j
    apply Finset.sup_le
    intro e he
    exact le_of_not_gt fun he' => (mem_support_iff.mp he) (h j e he')
  · intro h j e he
    by_contra hn
    exact (not_le_of_gt he) ((le_totalDegree (mem_support_iff.mpr hn)).trans (h j))

/-- A bound on an ambient polynomial stored as a graph is a bound on the
polynomial itself, including over finite coefficient rings. -/
theorem bounded_readPolynomial_iff (p : κ → MvPolynomial ι R) (d : ℕ) :
    (readPolynomial p).Bounded d ↔ ∀ j, (p j).totalDegree ≤ d := by
  rw [bounded_iff, polynomial_readPolynomial]

/-- Theorem 22.2a(3). Coefficient change preserves an upper bound even when
some nonzero high coefficients are annihilated. -/
theorem Bounded.change {G : Graph R ι κ} {d : ℕ} (h : G.Bounded d) (φ : R →+* S) :
    (G.change φ).Bounded d := by
  intro j e he
  rw [polynomial_change, coeff_map, h j e he, map_zero]

/-- Generic extraction and graph reading restrict to the prescribed degree submodules. -/
def boundedPolynomialEquiv (R : Type u) [CommRing R] (ι κ : Type v) (d : ℕ) :
    (κ → MvPolynomial.restrictTotalDegree ι R d) ≃ {G : Graph R ι κ // G.Bounded d} where
  toFun p := ⟨readPolynomial fun i => (p i).val, (bounded_readPolynomial_iff _ _).mpr
    fun i => (mem_restrictTotalDegree _ _ _).mp (p i).property⟩
  invFun g i := ⟨g.val.polynomial i,
    (mem_restrictTotalDegree _ _ _).mpr ((bounded_iff _ _).mp g.property i)⟩
  left_inv p := funext fun i => Subtype.ext
    (congrFun (polynomial_readPolynomial (fun j => (p j).val)) i)
  right_inv g := Subtype.ext (readPolynomial_polynomial g.val)

variable {α β : Type u}

/-- The Part 3 degree restriction is equivalent to the local high-coefficient tests. -/
theorem bounded_read_iff (F : NaturalMap R α β) (d : ℕ) :
    (read F).Bounded d ↔ ∀ j, extract F j ∈ MvPolynomial.restrictTotalDegree α R d := by
  rw [bounded_iff, ← extract_natural, natural_read]
  exact forall_congr' fun _ => (mem_restrictTotalDegree _ _ _).symm

/-- Theorem 22.2a(3) for a prescribed degree, using the bounded maps of Part 3. -/
def boundedEquiv (R : Type u) [CommRing R] (α β : Type u) (d : ℕ) :
    BoundedPolynomialNaturalMap R α β d ≃ {G : Graph R α β // G.Bounded d} where
  toFun F := ⟨read F.val, (bounded_read_iff F.val d).mpr F.property⟩
  invFun g := ⟨g.val.natural, (bounded_read_iff _ d).mp (by rw [read_natural]; exact g.property)⟩
  left_inv F := Subtype.ext (natural_read F.val)
  right_inv g := Subtype.ext (read_natural g.val)

/-- A bounded graph on a finite free chart is equivalent to the intrinsic
symmetric coefficient module used for module descent in Theorem 22.2a. -/
def symmetricEquiv (R : Type u) [CommRing R] (α β : Type u) [Finite α] [Finite β] (d : ℕ) :
    SymmetricCoefficientModule R (α → R) (β → R) d ≃
      {G : Graph R α β // G.Bounded d} :=
  (symmetricCoefficientNaturalEquiv R α β d).trans (boundedEquiv R α β d)

/-- Reading the general tuple from an intrinsic coefficient tensor returns its
coordinate polynomial in the actual Part 3 free chart equivalence. -/
theorem symmetricEquiv_polynomial [Finite α] [Finite β] (d : ℕ)
    (c : SymmetricCoefficientModule R (α → R) (β → R) d) (j : β) :
    (symmetricEquiv R α β d c).val.polynomial j =
      (symmetricCoefficientPolynomialEquiv R α β d c j).val := by
  change (read (symmetricCoefficientNaturalEquiv R α β d c).val).polynomial j = _
  rw [← extract_natural, natural_read, symmetricCoefficientNaturalEquiv_extract]

end

end SHIGURE.Reconstruction.Polynomial.Graph
