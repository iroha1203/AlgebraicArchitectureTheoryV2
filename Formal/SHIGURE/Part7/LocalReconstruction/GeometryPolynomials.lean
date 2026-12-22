import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialGraphs

/-! # Finite coefficient queries for raw polynomials (Example 22.2b)

## Implementation notes

A monomial has finite support on an arbitrary type of variables. A
polynomial is reconstructed by testing finiteness of its nonzero
coefficients on *all* monomials. For tuples these tables and the natural
graphs on all algebras of Theorem 22.2a(3) are equivalent. This identifies
the recovered coefficient change with the change of those graphs.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open MvPolynomial

namespace Coefficients

variable {R : Type v} [CommRing R] {I J : Type u}

/-- Only finitely many nonzero coefficient entries are permitted. -/
def finite (I : Type u) (R : Type v) [CommRing R] :
    {a : (I →₀ ℕ) → R // (Function.support a).Finite} ≃ MvPolynomial I R where
  toFun a := Finsupp.ofSupportFinite a.val a.property
  invFun p := ⟨fun n => coeff n p,
    p.support.finite_toSet.subset fun _ hn => mem_support_iff.mpr hn⟩
  left_inv _ := rfl
  right_inv _ := MvPolynomial.ext _ _ fun _ => rfl

/-- The coefficient tables, before making a single polynomial. -/
def rows (I : Type u) (R : Type v) [CommRing R] : Rows (MvPolynomial I R) :=
  ((Rows.entries fun _ : I →₀ ℕ => R).check fun a =>
    (Function.support a).Finite).pack (finite I R)

/-- Every coefficient is the original answer on every finite support. -/
theorem coefficient (t : (rows I R).Data) (m : I →₀ ℕ) (F : Finset (I →₀ ℕ)) (h : m ∈ F) :
    coeff m ((rows I R).assemble t) = t.val.entry F m h :=
  Tables.value_eq t.val F m h

/-- Finite coefficient queries for every polynomial in a tuple. -/
def tuple (R : Type v) [CommRing R] (I J : Type u) : Rows (J → MvPolynomial I R) :=
  Rows.family fun _ => rows I R

/-- Theorem 22.2a(3) converts exactly these finite coefficient tables into
the independent natural graph tables on all test algebras. -/
def natural (R : Type v) [CommRing R] (I J : Type u) :
    (tuple R I J).Data ≃ Polynomial.Graph R I J :=
  (tuple R I J).assemble.trans (Polynomial.Graph.polynomialEquiv R I J)

/-- All values on all tests agree with evaluation of the recovered tuple. -/
theorem app (t : (tuple R I J).Data) (T : Type (max u v)) [CommRing T] [Algebra R T]
    (x : I → T) (j : J) :
    (natural R I J t).app T x j = aeval x ((tuple R I J).assemble t j) :=
  Polynomial.Graph.app_readPolynomial _ _ _ _

/-- Evaluating on the universal tuple returns all the original coefficients. -/
theorem recover (t : (tuple R I J).Data) :
    (natural R I J t).polynomial = (tuple R I J).assemble t :=
  Polynomial.Graph.polynomial_readPolynomial _

/-- The coefficient map determined by the primitive graph is the actual change
of coefficients on each recovered polynomial. -/
theorem change {S : Type v} [CommRing S] (f : R →+* S)
    (t : (tuple R I J).Data) (j : J) :
    ((natural R I J t).change f).polynomial j =
      MvPolynomial.map f ((tuple R I J).assemble t j) := by
  rw [Polynomial.Graph.polynomial_change, recover]

end Coefficients

end SHIGURE.Reconstruction.Geometry
