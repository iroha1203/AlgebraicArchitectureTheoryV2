import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationCoefficientTransport

/-! # Bounded coefficients of actual all-algebra equation models

The coefficient foundation of Proposition 7.9 applies to any small family of
literal Part I equations. A solution is an array whose assembled primitive
polynomials make every residual coefficient vanish. The semantic target is
the independently defined `NaturalModel`, restricted by generic degree.

## Implementation notes

The solution predicate tests every original equation, output and monomial;
it does not take an already constructed model as its input certificate.
The unrestricted primitive correspondence supplies both inverse identities,
and the actual residual criterion constructs the all-algebra Law proofs.
Neither the equation index nor the primitive and sort vocabularies need be
finite. This is the bounded coefficient foundation of Proposition 7.9.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  {rank : sig.SortType → ℕ} {I : Type u}

/-- Proposition 7.9's coefficient solutions test the literal equations on the
assembled bounded primitives, retaining every output and every monomial. -/
def BoundedEquationCoefficients (R : Type u) [CommRing R]
    (E : I → ActualPolynomialEquation sig) (d : PrimitiveDegreeBounds sig) : Type u :=
  {c : BoundedPrimitiveCoefficientIndex rank d → R //
    ∀ i j m, coeff m ((E i).residual (boundedCoefficientStructure d c).toNatural j) = 0}

variable {R : Type u} [CommRing R]
  (E : I → ActualPolynomialEquation sig) (d : PrimitiveDegreeBounds sig)

/-- The bounded coefficient foundation of Proposition 7.9: residual solutions
classify every independently supplied bounded natural model of the actual
equation theory. Degree bounds are prescribed per primitive; the residual
criterion discharges all original Laws on all coefficient algebras. -/
def boundedEquationModelEquiv :
    BoundedEquationCoefficients R (rank := rank) E d ≃
      {A : NaturalModel R (equationTheory E) rank // A.val.HasDegreeBounds d} where
  toFun c :=
    ⟨naturalModelOfResidualCoefficients E
      (boundedCoefficientStructure d c.val).toNatural c.property, by
      change (boundedCoefficientStructure d c.val).toNatural.coefficients.HasDegreeBounds d
      rw [CoefficientStructure.coefficients_toNatural]
      exact boundedCoefficientStructure_hasDegreeBounds d c.val⟩
  invFun A :=
    ⟨(boundedPrimitivePolynomialEquiv d).symm ⟨A.val.val, A.property⟩, by
      have same :
          (boundedCoefficientStructure d
            ((boundedPrimitivePolynomialEquiv d).symm ⟨A.val.val, A.property⟩)).toNatural =
              A.val.val :=
        congrArg Subtype.val
          ((boundedPrimitivePolynomialEquiv d).apply_symm_apply ⟨A.val.val, A.property⟩)
      change ∀ i j m, coeff m ((E i).residual
        (boundedCoefficientStructure d
          ((boundedPrimitivePolynomialEquiv d).symm ⟨A.val.val, A.property⟩)).toNatural j) = 0
      rw [same]
      exact (equationTheory_holds_all_iff_coeff_zero E A.val.val).1 A.val.property⟩
  left_inv c := by
    apply Subtype.ext
    exact (boundedPrimitivePolynomialEquiv d).symm_apply_apply c.val
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    change (boundedPrimitivePolynomialEquiv d
      ((boundedPrimitivePolynomialEquiv d).symm ⟨A.val.val, A.property⟩)).val = A.val.val
    exact congrArg Subtype.val
      ((boundedPrimitivePolynomialEquiv d).apply_symm_apply ⟨A.val.val, A.property⟩)

/-- The equivalence uses precisely the natural primitives evaluated from the
original array, as opposed to choosing a different model with the same Laws. -/
theorem boundedEquationModelEquiv_naturalStructure
    (c : BoundedEquationCoefficients R (rank := rank) E d) :
    (boundedEquationModelEquiv E d c).val.val =
      (boundedCoefficientStructure d c.val).toNatural := rfl

/-- Forgetting the bounds gives the existing actual-equation polynomial
correspondence on exactly the assembled primitive coefficient structure. -/
theorem boundedEquationModelEquiv_eq_equationModelPolynomialEquiv
    (c : BoundedEquationCoefficients R (rank := rank) E d) :
    (boundedEquationModelEquiv E d c).val =
      equationModelPolynomialEquiv E
        ⟨boundedCoefficientStructure d c.val, c.property⟩ := rfl

/-- Coefficient reconstruction followed by inverse extraction keeps the
entire solution array, including its constant and quantity entries. -/
theorem boundedEquationModelEquiv_symm_apply_apply
    (c : BoundedEquationCoefficients R (rank := rank) E d) :
    (boundedEquationModelEquiv E d).symm (boundedEquationModelEquiv E d c) = c :=
  (boundedEquationModelEquiv E d).symm_apply_apply c

/-- Every independent bounded all-algebra model is recovered, with the same
natural structure and original equation-theory satisfaction proof. -/
theorem boundedEquationModelEquiv_apply_symm_apply
    (A : {A : NaturalModel R (equationTheory E) rank // A.val.HasDegreeBounds d}) :
    boundedEquationModelEquiv E d ((boundedEquationModelEquiv E d).symm A) = A :=
  (boundedEquationModelEquiv E d).apply_symm_apply A

/-- The inverse reads the actual generic coefficient of each total primitive. -/
theorem boundedEquationModelEquiv_symm_total
    (A : {A : NaturalModel R (equationTheory E) rank // A.val.HasDegreeBounds d})
    (f : sig.Total) (j : Fin (rank (sig.totalArity f).output))
    (ν : BoundedMonomial (InputCoordinate rank (sig.totalArity f).inputs) (d.total f)) :
    ((boundedEquationModelEquiv E d).symm A).val (.inl ⟨f, j, ν⟩) =
      coeff ν.val (A.val.val.coefficients.total f j) := rfl

/-- The inverse retains the original quantity coefficient and typed arity. -/
theorem boundedEquationModelEquiv_symm_quantity
    (A : {A : NaturalModel R (equationTheory E) rank // A.val.HasDegreeBounds d})
    (q : sig.Quantity) (j : Fin (rank (sig.quantityArity q).output))
    (ν : BoundedMonomial (InputCoordinate rank (sig.quantityArity q).inputs) (d.quantity q)) :
    ((boundedEquationModelEquiv E d).symm A).val (.inr ⟨q, j, ν⟩) =
      coeff ν.val (A.val.val.coefficients.quantity q j) := rfl

/-- Evaluation produces an actual Part I model of the same equation theory. -/
def boundedEquationModel (c : BoundedEquationCoefficients R (rank := rank) E d)
    (S : Type u) [CommRing S] [Algebra R S] : Model (equationTheory E) :=
  (boundedEquationModelEquiv E d c).val.evaluate S

/-- The actual model has exactly the primitive structure assembled from the
bounded array, on every coefficient algebra. -/
theorem boundedEquationModel_obj
    (c : BoundedEquationCoefficients R (rank := rank) E d)
    (S : Type u) [CommRing S] [Algebra R S] :
    (boundedEquationModel E d c S).obj =
      (boundedCoefficientStructure d c.val).toNatural.toStructure S := rfl

/-- Every total primitive in the actual model evaluates its bounded polynomial
on all scalar coordinates of the original typed assignment. -/
theorem boundedEquationModel_total
    (c : BoundedEquationCoefficients R (rank := rank) E d)
    (S : Type u) [CommRing S] [Algebra R S] (f : sig.Total)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.totalArity f).inputs)
    (j : Fin (rank (sig.totalArity f).output)) :
    (boundedEquationModel E d c S).obj.total f xs j =
      aeval (assignmentCoordinatesEquiv rank S _ xs)
        ((boundedCoefficientStructure d c.val).total f j) := rfl

/-- Every quantity in the actual model evaluates the polynomial at its own
typed inputs and output coordinate. -/
theorem boundedEquationModel_quantity
    (c : BoundedEquationCoefficients R (rank := rank) E d)
    (S : Type u) [CommRing S] [Algebra R S] (q : sig.Quantity)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.quantityArity q).inputs)
    (j : Fin (rank (sig.quantityArity q).output)) :
    (boundedEquationModel E d c S).obj.quantity q xs j =
      aeval (assignmentCoordinatesEquiv rank S _ xs)
        ((boundedCoefficientStructure d c.val).quantity q j) := rfl

/-- Residual coefficients discharge the original theory on every algebra. -/
theorem boundedEquationModel_holds
    (c : BoundedEquationCoefficients R (rank := rank) E d)
    (S : Type u) [CommRing S] [Algebra R S] :
    (equationTheory E).Holds (boundedEquationModel E d c S).obj :=
  (boundedEquationModel E d c S).property

/-- The all-Law readout uses each literal Part I Law with its original index. -/
theorem boundedEquationModel_law
    (c : BoundedEquationCoefficients R (rank := rank) E d)
    (S : Type u) [CommRing S] [Algebra R S] (i : I) :
    (E i).toLaw.Holds (boundedEquationModel E d c S).obj :=
  boundedEquationModel_holds E d c S i

namespace BoundedEquationCoefficients

variable {E d} {S T : Type u} [CommRing S] [CommRing T]

/-- Entrywise coefficient change preserves every original residual equation;
the proof uses actual polynomial transport, without assumptions on the map. -/
def map (c : BoundedEquationCoefficients R (rank := rank) E d) (f : R →+* S) :
    BoundedEquationCoefficients S (rank := rank) E d :=
  ⟨fun i => f (c.val i), by
    intro i j m
    rw [boundedCoefficientStructure_map, CoefficientStructure.toNatural_map,
      ActualPolynomialEquation.residual_coeff_baseChange, c.property, map_zero]⟩

/-- Coefficient transport reads the supplied ring map at the original index. -/
theorem map_val (c : BoundedEquationCoefficients R (rank := rank) E d) (f : R →+* S)
    (i : BoundedPrimitiveCoefficientIndex rank d) :
    (c.map f).val i = f (c.val i) := rfl

/-- Identity transport fixes the whole residual-satisfying coefficient array. -/
theorem map_id (c : BoundedEquationCoefficients R (rank := rank) E d) :
    c.map (RingHom.id R) = c := by
  apply Subtype.ext
  rfl

/-- Successive coefficient changes give the same solution as the composite. -/
theorem map_comp (c : BoundedEquationCoefficients R (rank := rank) E d)
    (f : R →+* S) (g : S →+* T) : (c.map f).map g = c.map (g.comp f) := by
  apply Subtype.ext
  rfl

end BoundedEquationCoefficients

variable {S : Type u} [CommRing S]

/-- The actual bounded-model equivalence commutes with arbitrary coefficient
maps, retaining the full natural model and its original degree bounds. -/
theorem boundedEquationModelEquiv_baseChange (f : R →+* S)
    (c : BoundedEquationCoefficients R (rank := rank) E d) :
    boundedEquationModelEquiv E d (c.map f) =
      ⟨(boundedEquationModelEquiv E d c).val.baseChange f,
        NaturalStructure.HasDegreeBounds.baseChange d
          (boundedEquationModelEquiv E d c).property f⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  change (boundedCoefficientStructure d (fun i => f (c.val i))).toNatural =
    (boundedCoefficientStructure d c.val).toNatural.baseChange f
  rw [boundedCoefficientStructure_map, CoefficientStructure.toNatural_map]

/-- Inverse extraction transports every solution entry by the same ring map;
the semantic input remains an independently supplied bounded natural model. -/
theorem boundedEquationModelEquiv_symm_baseChange (f : R →+* S)
    (A : {A : NaturalModel R (equationTheory E) rank // A.val.HasDegreeBounds d}) :
    (boundedEquationModelEquiv E d).symm
        ⟨A.val.baseChange f,
          NaturalStructure.HasDegreeBounds.baseChange d A.property f⟩ =
      ((boundedEquationModelEquiv E d).symm A).map f := by
  apply Subtype.ext
  change (boundedPrimitivePolynomialEquiv d).symm
      ⟨A.val.val.baseChange f,
        NaturalStructure.HasDegreeBounds.baseChange d A.property f⟩ =
    fun i => f ((boundedPrimitivePolynomialEquiv d).symm ⟨A.val.val, A.property⟩ i)
  exact boundedPrimitivePolynomialEquiv_symm_baseChange d f ⟨A.val.val, A.property⟩

end SHIGURE.PolynomialRealizations
