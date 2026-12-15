import Formal.SHIGURE.Part4.HomologicalFoundations.MinorExtend
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.FinitePresentation

/-!
# Adding finitely many redundant generators (Appendix C.9, Lemma C.11)

Implementation notes. Adding a free summand to the cover and mapping it
to zero gives the diagonal form of the enlarged presentation. We retain the
coordinate equivalence and cardinality so that no rank hypothesis on R is needed.
-/

noncomputable section
namespace SHIGURE.Fitting

open Matrix
universe u v w x z
variable {R : Type u} [CommRing R] {M : Type z} [AddCommGroup M] [Module R M]
  {m : Type v} {n : Type w}

/-- Split off the new coordinate at the right in C.11. -/
def splitLast (R : Type u) [CommRing R] (m : Type v) :
    (Option m → R) ≃ₗ[R] (m → R) × R :=
  (LinearEquiv.piOptionEquivProd R (M := fun _ : Option m => R)).trans
    (LinearEquiv.prodComm R _ _)

/-- Action of the diagonal extension in split coordinates. -/
theorem splitLast_extend [Fintype n] (D : Matrix m n R) (y : Option n → R) :
    splitLast R m ((extend D) *ᵥ y) = (D *ᵥ (splitLast R n y).1, (splitLast R n y).2) := by
  change ((fun i => ((extend D) *ᵥ y) (some i)), ((extend D) *ᵥ y) none) =
    (D *ᵥ (fun i => y (some i)), y none)
  apply Prod.ext
  · funext i
    simp [mulVec, dotProduct, Fintype.sum_option]
  · simp [mulVec, dotProduct, Fintype.sum_option]

/-- C.11, adjoining one generator mapping to zero and its defining relation
preserves exactness. -/
theorem exact_extend [Fintype n] {D : Matrix m n R} {p : (m → R) →ₗ[R] M}
    (hd : Function.Exact D.mulVecLin p) :
    Function.Exact (extend D).mulVecLin
      (fun y => p (splitLast R m y).1) := by
  intro y
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (hd _).mp h
    refine ⟨(splitLast R n).symm (x, (splitLast R m y).2), ?_⟩
    apply (splitLast R m).injective
    rw [mulVecLin_apply, splitLast_extend, LinearEquiv.apply_symm_apply]
    exact Prod.ext hx rfl
  · rintro ⟨x, rfl⟩
    change p (splitLast R m ((extend D) *ᵥ x)).1 = 0
    rw [splitLast_extend]
    exact (hd _).mpr ⟨(splitLast R n x).1, rfl⟩

/-- The convention on nonpositive orders is compatible with C.11 even
when both orders truncate to zero. -/
theorem ofMatrix_extend [Fintype m] (D : Matrix m n R) (i : ℕ) :
    ofMatrix (extend D) i = ofMatrix D i := by
  rw [ofMatrix_eq_minors, ofMatrix_eq_minors, Fintype.card_option]
  by_cases hi : i ≤ Fintype.card m
  · rw [show Fintype.card m + 1 - i = Fintype.card m - i + 1 by omega, minors_extend]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega), minors_zero,
      minors_zero]

/-- Adding any finite free summand gives another presentation with the same
Fitting ideals. Its projection to the old coordinates describes the cover. -/
theorem stabilize [Fintype m] [Fintype n] {D : Matrix m n R} {p : (m → R) →ₗ[R] M}
    (hd : Function.Exact D.mulVecLin p) (t : Type x) [ht : Fintype t] :
    ∃ (a : Type v) (b : Type w) (_ : Fintype a) (_ : Fintype b) (E : Matrix a b R)
      (e : (a → R) ≃ₗ[R] (m → R) × (t → R)),
      Fintype.card a = Fintype.card m + Fintype.card t ∧
      Function.Exact E.mulVecLin (fun y => p (e y).1) ∧
      ∀ i, ofMatrix E i = ofMatrix D i := by
  revert t
  refine Fintype.induction_empty_option ?_ ?_ ?_
  case refine_2 =>
    refine ⟨m, n, inferInstance, inferInstance, D, LinearEquiv.prodUnique.symm, by simp, ?_,
      fun _ => rfl⟩
    exact hd
  case refine_1 =>
    intro α β _ e ih
    letI := Fintype.ofEquiv _ e.symm
    obtain ⟨a, b, ha, hb, E, f, hc, he, hi⟩ := ih
    refine ⟨a, b, ha, hb, E, f.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _)
      (LinearEquiv.piCongrLeft R (fun _ : β => R) e)), ?_, he, hi⟩
    rw [hc, Fintype.card_congr e]
  case refine_3 =>
    intro α _ ih
    obtain ⟨a, b, ha, hb, E, f, hc, he, hi⟩ := ih
    let g := (splitLast R a).trans ((f.prodCongr (LinearEquiv.refl R R)).trans
      ((LinearEquiv.prodAssoc R _ _ _).trans
        ((LinearEquiv.refl R _).prodCongr (splitLast R α).symm)))
    refine ⟨Option a, Option b, inferInstance, inferInstance, extend E, g, ?_, ?_,
      fun i => (ofMatrix_extend E i).trans (hi i)⟩
    · rw [Fintype.card_option, Fintype.card_option, hc, Nat.add_assoc]
    · let q := p.comp ((LinearMap.fst R _ _).comp f.toLinearMap)
      exact exact_extend (p := q) (D := E) he

end SHIGURE.Fitting
