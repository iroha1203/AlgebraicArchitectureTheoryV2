import Formal.SHIGURE.Part4.Ariadne.CompareAllCriterion

/-! # The comparison with an identified target defect -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open HomologicalComplex
variable (F : C ⟶ D) (δ : C.X 2) (ε : D.X 2) (e : F.f 2 δ = ε)

/-- Compare with a named defect in the target after identifying the image. -/
def compareTo : Object C δ ⥤ Object D ε := by
  subst ε
  exact compare F δ

/-- Identifying the target defect does not change degree one. -/
theorem compareTo_value (a : Object C δ) :
    ((compareTo F δ ε e).obj a).value = F.f 1 a.value := by
  subst ε
  rfl

/-- Identifying the target defect does not change degree zero. -/
theorem compareTo_label {a b : Object C δ} (f : a ⟶ b) :
    ((compareTo F δ ε e).map f).label = F.f 0 f.label := by
  subst ε
  rfl

/-- Equality transport keeps the zero label. -/
theorem Move.eq_label {a b : Object C δ} (u : a = b) :
    (eqToHom u).label = 0 := by subst b; rfl

/-- Composition remembers the sum of both labels. -/
theorem Move.comp_label {a b c : Object C δ} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).label = f.label + g.label := rfl

/-- To compare two functors it suffices to compare their cochain values and labels. -/
theorem functor_ext {A : Type*} [Category* A] {P Q : A ⥤ Object C δ}
    (e : ∀ a, (P.obj a).value = (Q.obj a).value)
    (d : ∀ {a b} (f : a ⟶ b), (P.map f).label = (Q.map f).label) : P = Q := by
  refine CategoryTheory.Functor.ext (fun a => Object.ext (e a)) ?_
  intro a b f
  apply Move.ext
  rw [Move.comp_label, Move.comp_label, Move.eq_label, Move.eq_label, zero_add, add_zero]
  exact d f

/-- A named target defect permits the same application of Theorem 11.22. -/
theorem compareTo_equivalence (z : C.d 2 3 δ = 0)
    (low : IsIso (homologyMap F 0) ∧ IsIso (homologyMap F 1) ∧ Mono (homologyMap F 2)) :
    (compareTo F δ ε e).IsEquivalence := by
  subst ε
  exact (criterion F).mpr low δ z

/-- Transport sufficiency through equivalences reading objects and arrows. -/
theorem through_square {A B : Type*} [Category* A] [Category* B]
    (P : A ⥤ B) (U : A ⥤ Object C δ) (V : B ⥤ Object D ε)
    (s : P ⋙ V = U ⋙ compareTo F δ ε e)
    (a : U.IsEquivalence) (b : V.IsEquivalence) (z : C.d 2 3 δ = 0)
    (low : IsIso (homologyMap F 0) ∧ IsIso (homologyMap F 1) ∧ Mono (homologyMap F 2)) :
    P.IsEquivalence := by
  letI := compareTo_equivalence F δ ε e z low
  letI : (P ⋙ V).IsEquivalence := by rw [s]; infer_instance
  exact Functor.isEquivalence_of_comp_right P V

end SHIGURE.Ariadne.Recovery
