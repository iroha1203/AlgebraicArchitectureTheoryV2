import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedFace

/-!
# An algebra section for free algebras (Appendix C.1)

The map taking an element to its name does not preserve zero. Naming
just the variables and extending by substitution gives an algebra map.
Iterate the free algebra functor on this section for the last extra degeneracy.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory PolynomialResolution MvPolynomial
universe u
variable (k ι : Type u) [CommRing k]

/-- Split evaluation by choosing the name of each variable as its lift. -/
def freeSection : MvPolynomial ι k →ₐ[k] stage (CommAlgCat.of k (MvPolynomial ι k)) 1 :=
  aeval fun i => name (CommAlgCat.of k (MvPolynomial ι k)) 0 (X i)

/-- Evaluation on this algebra section is the identity for every set of variables. -/
theorem freeSection_spec :
    (evaluate (CommAlgCat.of k (MvPolynomial ι k)) 0).comp (freeSection k ι) =
      AlgHom.id k (MvPolynomial ι k) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply, freeSection, aeval_X, evaluate_name]
  rfl

/-- Even on the polynomial algebra, this section differs from the set section. -/
theorem freeSection_ne [Nontrivial k] :
    freeSection k ι 0 ≠ name (CommAlgCat.of k (MvPolynomial ι k)) 0 0 := by
  rw [map_zero]
  exact (name_zero_ne _ _).symm

variable {k} (A : CommAlgCat.{u} k) (s : A →ₐ[k] stage A 1)

/-- Insert the algebra section at the innermost layer of the polynomial stage. -/
def insertSection : (n : ℕ) → stage A n →ₐ[k] stage A (n+1)
  | 0 => s
  | n+1 => aeval fun x => name A (n+1) (insertSection n x)

/-- The extra degeneracy on a variable is obtained by changing its label. -/
theorem insertSection_name (n : ℕ) (x : stage A n) :
    insertSection A s (n+1) (name A n x) = name A (n+1) (insertSection A s n x) := by
  rw [insertSection]
  exact aeval_X _ _

/-- The zeroth face commutes with insertion, down to the augmentation. -/
theorem evaluate_insert (n : ℕ) :
    (evaluate A (n+1)).comp (insertSection A s (n+1)) =
      (insertSection A s n).comp (evaluate A n) := by
  apply stage_ext
  intro x
  rw [AlgHom.comp_apply, insertSection_name, evaluate_name, AlgHom.comp_apply, evaluate_name]

/-- In degree one, the earlier faces use the augmentation formula. -/
private theorem face_insert_zero (i : Fin 2) :
    (polyFace A i.castSucc).comp (insertSection A s 2) =
      (insertSection A s 1).comp (polyFace A i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change (polyFace A (0 : Fin 3)).comp _ = _
    unfold polyFace
    erw [first_face, first_face]
    exact evaluate_insert A s 1
  · obtain rfl := Fin.eq_zero j
    apply stage_ext
    intro x
    rw [AlgHom.comp_apply, insertSection_name, AlgHom.comp_apply]
    unfold polyFace
    change pull A (SimplexCategory.δ (0 : Fin 2).succ).toOrderHom
      (name A 2 (insertSection A s 1 x)) =
      insertSection A s 1 (pull A (SimplexCategory.δ (1 : Fin 2)).toOrderHom (name A 1 x))
    rw [face_name, second_face, insertSection_name, first_face, augmentation_eval]
    exact congrArg (name A 1) (DFunLike.congr_fun (evaluate_insert A s 0) x)

/-- All earlier faces commute with the last extra degeneracy. -/
theorem face_insert (n : ℕ) (i : Fin (n+2)) :
    (polyFace A i.castSucc).comp (insertSection A s (n+2)) =
      (insertSection A s (n+1)).comp (polyFace A i) := by
  induction n with
  | zero =>
    exact face_insert_zero A s i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (polyFace A (0 : Fin (n+4))).comp _ = _
      unfold polyFace
      erw [first_face, first_face]
      exact evaluate_insert A s (n+2)
    · apply stage_ext
      intro x
      rw [AlgHom.comp_apply, insertSection_name, AlgHom.comp_apply]
      unfold polyFace
      rw [Fin.castSucc_succ]
      refine (face_name A (n+1) j.castSucc (insertSection A s (n+2) x)).trans ?_
      refine (congrArg (name A (n+2)) (DFunLike.congr_fun (ih j) x)).trans ?_
      exact (insertSection_name A s (n+1) (polyFace A j x)).symm.trans
        (congrArg (insertSection A s (n+2)) (face_name A n j x).symm)

variable (hs : (evaluate A 0).comp s = AlgHom.id k A)
include hs

/-- Insertion preserves the map to the augmented algebra. -/
theorem augment_insert (n : ℕ) :
    (pull A (empty (n+1))).comp (insertSection A s n) = pull A (empty n) := by
  induction n with
  | zero =>
    have h : empty 0 = OrderHom.id := OrderHom.ext _ _ (funext fun i => Fin.elim0 i)
    rw [augmentation_eval, h, pull_id]
    exact hs
  | succ n ih =>
    apply stage_ext
    intro x
    rw [AlgHom.comp_apply, insertSection_name, augment_name, augment_name]
    exact DFunLike.congr_fun ih x

/-- The last face cancels the insertion. -/
theorem last_insert (n : ℕ) :
    (polyFace A (Fin.last (n+1))).comp (insertSection A s (n+1)) =
      AlgHom.id k (stage A (n+1)) := by
  induction n with
  | zero =>
    apply stage_ext
    intro x
    rw [AlgHom.comp_apply, insertSection_name]
    unfold polyFace
    erw [second_face, augmentation_eval]
    exact congrArg (name A 0) (DFunLike.congr_fun hs x)
  | succ n ih =>
    apply stage_ext
    intro x
    rw [AlgHom.comp_apply, insertSection_name]
    unfold polyFace
    erw [face_name A n (Fin.last (n+1))]
    exact congrArg (name A (n+1)) (DFunLike.congr_fun ih x)

end SHIGURE.Cotangent
