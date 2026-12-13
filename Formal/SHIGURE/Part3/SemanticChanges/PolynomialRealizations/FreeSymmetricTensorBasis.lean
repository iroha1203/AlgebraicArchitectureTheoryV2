import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreePieces
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Unordered basis tensors in the actual permutation quotient

Implementation notes: `Sym.symEquivSym'` makes ordering independence a quotient
lift. The induced permutation acts on the actual tensor slots and is killed by
`SymmetricPower.tprod_equiv`. This constructs unordered tensors without choosing
an order on the possibly infinite basis index or averaging over permutations.
-/

universe u v w
noncomputable section
namespace SHIGURE.PolynomialRealizations

open scoped Classical

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {κ : Type w}

/-- Lift a permutation of basis lists to tensor slots for Proposition 7.9(3). The ring parameter
fixes the universe of those slots. -/
private def vectorPermutation (_R : Type u) {n : ℕ} {x y : List.Vector κ n}
    (h : x.val.Perm y.val) : Equiv.Perm (ULift.{u} (Fin n)) := by
  classical
  let e : Fin x.val.length ≃ Fin y.val.length :=
    Equiv.ofBijective h.idxBij ⟨h.idxBij_injective, h.idxBij_surjective⟩
  exact Equiv.ulift.trans <|
    (finCongr x.property.symm).trans <|
      e.trans <| (finCongr y.property).trans Equiv.ulift.symm

omit [CommRing R] in
/-- The lifted permutation matches each basis index, making the symmetric tensor in Proposition
7.9(3) independent of list order. -/
private theorem vectorPermutation_get {n : ℕ} {x y : List.Vector κ n}
    (h : x.val.Perm y.val) (i : ULift.{u} (Fin n)) :
    y.get ((vectorPermutation (_R := R) h i).down) = x.get i.down := by
  classical
  simpa only [vectorPermutation, Equiv.trans_apply, Equiv.ulift_apply,
    Equiv.ulift_symm_apply, finCongr_apply, List.Vector.get_eq_get_toList]
    using h.getElem_idxBij_eq_getElem (Fin.cast x.property.symm i.down)

/-- A basis tensor indexed by an unordered tuple; order changes vanish in mathlib's quotient. -/
def symBasisTensor (b : Module.Basis κ R M) {n : ℕ} (s : Sym κ n) :
    SymmetricDegree R M n :=
  Quotient.liftOn (Sym.symEquivSym' s)
    (fun x : List.Vector κ n => SymmetricPower.tprod R (fun i => b (x.get i.down)))
    (fun x y h => by
      have hh : (fun i : ULift.{u} (Fin n) => b (y.get i.down)) ∘
          vectorPermutation (_R := R) h = (fun i => b (x.get i.down)) := by
        funext i
        exact congrArg b (vectorPermutation_get (R := R) h i)
      change SymmetricPower.tprod R (fun i : ULift.{u} (Fin n) => b (x.get i.down)) =
        SymmetricPower.tprod R (fun i : ULift.{u} (Fin n) => b (y.get i.down))
      rw [← hh]
      exact SymmetricPower.tprod_equiv (R := R) (M := M)
        (vectorPermutation (_R := R) h) (fun i => b (y.get i.down)))

/-- The unordered construction recovers every ordered basis tensor. -/
@[simp] theorem symBasisTensor_ofVector (b : Module.Basis κ R M) {n : ℕ}
    (x : List.Vector κ n) :
    symBasisTensor b (Sym.ofVector x) =
      SymmetricPower.tprod R (fun i : ULift.{u} (Fin n) => b (x.get i.down)) := rfl

/-- An ordered basis index tuple, viewed as an unordered tuple. -/
def basisTupleSym {n : ℕ} (p : ULift.{u} (Fin n) → κ) : Sym κ n :=
  Sym.ofVector (List.Vector.ofFn (fun i => p (ULift.up i)))

/-- Every tuple is recovered independently of its ordering. -/
@[simp] theorem symBasisTensor_basisTupleSym (b : Module.Basis κ R M) {n : ℕ}
    (p : ULift.{u} (Fin n) → κ) :
    symBasisTensor b (basisTupleSym p) = SymmetricPower.tprod R (fun i => b (p i)) := by
  rw [basisTupleSym, symBasisTensor_ofVector]
  congr 1
  funext i
  simp only [List.Vector.get_ofFn, ULift.up_down]

/-- Expand the monomial of a multiset as a product of variables to read unordered basis tensors in
Proposition 7.9(3). -/
private theorem monomial_multiset (s : Multiset κ) :
    MvPolynomial.monomial (Multiset.toFinsupp s) (1 : R) =
      (s.map (MvPolynomial.X : κ → MvPolynomial κ R)).prod := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.toFinsupp_zero]
  | cons a s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, MvPolynomial.monomial_single_add,
      pow_one, ih,
      Multiset.map_add, Multiset.map_singleton, Multiset.prod_add,
      Multiset.prod_singleton]

/-- The free monomial readout of an unordered tensor is the product of its variables. -/
theorem monomial_basisTupleSym {n : ℕ} (p : ULift.{u} (Fin n) → κ) :
    MvPolynomial.monomial
        ((Sym.equivNatSum κ n (basisTupleSym p)).val) (1 : R) =
      ∏ i, MvPolynomial.X (R := R) (p i) := by
  classical
  rw [show (Sym.equivNatSum κ n (basisTupleSym p)).val =
      Multiset.toFinsupp ((List.ofFn (fun i => p (ULift.up i)) : List κ) : Multiset κ)
      from by
        change Multiset.toFinsupp ((List.Vector.ofFn (fun i => p (ULift.up i))).toList :
          Multiset κ) = _
        rw [List.Vector.toList_ofFn], monomial_multiset]
  simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  exact Equiv.ulift.symm.prod_comp (fun i : ULift.{u} (Fin n) =>
    MvPolynomial.X (R := R) (p i))

end SHIGURE.PolynomialRealizations
