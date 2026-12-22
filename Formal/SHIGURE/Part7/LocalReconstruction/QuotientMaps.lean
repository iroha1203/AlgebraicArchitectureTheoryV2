import Formal.SHIGURE.Part7.LocalReconstruction.QuotientGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialGraphs

/-! # Quotient classes, ambient operations and bounded representatives

## Implementation notes

A graph on solutions determines classes in the coordinate quotient. Existence
of a bounded tuple of lifts is a property of those classes. A retained ambient
operation is different data, since its graph is tested on all ambient inputs.
We compare both notions to substitution at the universal tuple before using
them in the Busy example of Theorem 22.2a.
-/

universe u

namespace SHIGURE.Reconstruction.Equation

open MvPolynomial

noncomputable section

variable {R : Type u} [CommRing R] {P Q : Presentation R}

namespace Graph

/-- An ambient polynomial tuple represents the recovered coordinate classes. -/
def Represents (G : Graph P Q) (p : Fin Q.rank → MvPolynomial (Fin P.rank) R) : Prop :=
  ∀ j, P.classOf (p j) = G.pull (Q.classOf (X j))

/-- Every graph on the equality subfunctor has ambient representatives. No choice
of these polynomials forms part of the graph or of the quotient homomorphism. -/
theorem exists_representative (G : Graph P Q) : ∃ p, G.Represents p := by
  have h (j : Fin Q.rank) := P.classOf_surjective (G.pull (Q.classOf (X j)))
  exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

/-- A change of representative does not affect the graph precisely when each
difference lies in the original source ideal. -/
theorem represents_iff_sub_mem (G : Graph P Q)
    {p : Fin Q.rank → MvPolynomial (Fin P.rank) R} (hp : G.Represents p)
    (q : Fin Q.rank → MvPolynomial (Fin P.rank) R) :
    G.Represents q ↔ ∀ j, q j - p j ∈ P.ideal := by
  unfold Represents
  exact forall_congr' fun j => by rw [← hp j, P.classOf_eq]

/-- Theorem 22.2a(3). A tuple represents the classes exactly when its ambient
evaluation agrees with the graph on all input solutions. -/
theorem represents_iff (G : Graph P Q) (p : Fin Q.rank → MvPolynomial (Fin P.rank) R) :
    G.Represents p ↔ ∀ (A : CommAlgCat.{u} R) (x : P.Point A) (j : Fin Q.rank),
      aeval x.val (p j) = (G.app A x).val j := by
  constructor
  · intro hp A x j
    rw [G.app_val, ← hp j, P.ev_classOf]
  · intro h j
    have e := h (CommAlgCat.of R P.Coord) P.universal j
    change aeval P.universal.val (p j) = (G.app P.Coord P.universal).val j at e
    rw [G.pull_X, ← e, ← P.ev_classOf, P.ev_universal]
    rfl

/-- A bound on representatives quantifies over lifts of the classes. It does not
specify an ambient operation. -/
def HasBound (G : Graph P Q) (d : ℕ) : Prop :=
  ∃ p, G.Represents p ∧ ∀ j, (p j).totalDegree ≤ d

/-- The graph of an ambient operation factors through the equation subfunctor
with the specified output graph exactly when the two tables agree on solutions. -/
def Factors (G : Graph P Q) (F : Polynomial.Graph R (Fin P.rank) (Fin Q.rank)) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (x : P.Point A), F.app A x.val = (G.app A x).val

/-- The universal tuple detects the factorization of a specified ambient graph. -/
theorem factors_iff (G : Graph P Q) (F : Polynomial.Graph R (Fin P.rank) (Fin Q.rank)) :
    G.Factors F ↔ G.Represents F.polynomial := by
  rw [represents_iff]
  simp only [Factors, Polynomial.Graph.aeval_polynomial, funext_iff]

/-- Given the ambient graph, its restriction to the solution tuples is unique. -/
theorem Factors.unique {G H : Graph P Q} {F : Polynomial.Graph R (Fin P.rank) (Fin Q.rank)}
    (hG : G.Factors F) (hH : H.Factors F) : G = H :=
  ext fun A x => Subtype.ext ((hG A x).symm.trans (hH A x))

/-- For a specified ambient operation, the classes and a factorization graph
exist exactly when the output at the generic input solves the target equations. -/
theorem exists_factors_iff (P Q : Presentation R)
    (F : Polynomial.Graph R (Fin P.rank) (Fin Q.rank)) :
    (∃ G : Graph P Q, G.Factors F) ↔ Q.Holds (F.app P.Coord P.universal.val) := by
  constructor
  · rintro ⟨G, hG⟩
    have he : F.app P.Coord P.universal.val = (G.app P.Coord P.universal).val :=
      hG (CommAlgCat.of R P.Coord) P.universal
    rw [he]
    exact (G.app P.Coord P.universal).property
  · intro h
    let y : Q.Point P.Coord := ⟨_, h⟩
    refine ⟨read (Q.ev y), (factors_iff _ _).mpr ?_⟩
    intro j
    rw [pull_read, Q.ev_X]
    change P.classOf (F.polynomial j) = F.app P.Coord P.universal.val j
    rw [← F.aeval_polynomial, ← P.ev_classOf, P.ev_universal]
    rfl

end Graph

/-- Theorem 22.2a(3). A designated ambient operation and the factorization
through the partial carrier are retained separately when the record calls for both. -/
structure Ambient (P Q : Presentation R) where
  /-- Finite graph observations on the entire ambient space. -/
  operation : Polynomial.Graph R (Fin P.rank) (Fin Q.rank)
  /-- Finite graph observations on the solution tuples alone. -/
  restricted : Graph P Q
  /-- Factorization is a pointwise equality at every input solution. -/
  factor : restricted.Factors operation

namespace Ambient

/-- Retaining the entire ambient graph determines the restricted graph as well. -/
@[ext] theorem ext {F G : Ambient P Q} (h : F.operation = G.operation) : F = G := by
  obtain ⟨f, g, hg⟩ := F
  obtain ⟨f', g', hg'⟩ := G
  change f = f' at h
  subst f'
  cases hg.unique hg'
  rfl

/-- All ambient coefficients and the universal factorization condition recover
the two complete graph families. -/
def equiv (P Q : Presentation R) :
    Ambient P Q ≃ {p : Fin Q.rank → MvPolynomial (Fin P.rank) R //
      Q.Holds ((Polynomial.Graph.readPolynomial p).app P.Coord P.universal.val)} where
  toFun F := ⟨F.operation.polynomial, by
    rw [Polynomial.Graph.readPolynomial_polynomial]
    exact (Graph.exists_factors_iff P Q _).mp ⟨F.restricted, F.factor⟩⟩
  invFun p :=
    let h := (Graph.exists_factors_iff P Q _).mpr p.property
    ⟨_, h.choose, h.choose_spec⟩
  left_inv F := ext (Polynomial.Graph.readPolynomial_polynomial F.operation)
  right_inv p := Subtype.ext (Polynomial.Graph.polynomial_readPolynomial p.val)

/-- A bounded retained ambient presentation supplies a witness to the degree
condition on classes. Its coefficients are still present in the ambient graph. -/
theorem hasBound (F : Ambient P Q) (d : ℕ)
    (h : ∀ i, (F.operation.polynomial i).totalDegree ≤ d) : F.restricted.HasBound d :=
  ⟨F.operation.polynomial, (F.restricted.factors_iff _).mp F.factor, h⟩

end Ambient

end

end SHIGURE.Reconstruction.Equation
