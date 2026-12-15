import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialGenerators
import Mathlib.RingTheory.Extension.Generators
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedProjective

/-!
# Polynomial presentations in every simplicial degree (C.1)

Each stage is augmented by the pullback along the empty ordinal.
Use this very map to give the target its algebra structure, so the
maps of extensions act by the original simplicial operators.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Algebra PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- A set section of the iterated evaluation. -/
def sectionAt : (n : ℕ) → A → stage A n
  | 0 => id
  | n+1 => name A n ∘ sectionAt n

/-- Each extra name evaluates to its label under the augmentation. -/
theorem augment_name (n : ℕ) (x : stage A n) :
    pull A (empty (n+1)) (name A n x) = pull A (empty n) x := by
  cases n with
  | zero =>
    have h : empty 0 = OrderHom.id := OrderHom.ext _ _ (funext fun i => Fin.elim0 i)
    rw [augmentation_eval, evaluate_name, h, pull_id]
    rfl
  | succ n =>
    have e := pull_empty A (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom
    erw [← e, AlgHom.comp_apply, first_face, evaluate_name]
    rfl

/-- Iterated naming splits the augmentation in every degree. -/
theorem augment_section (n : ℕ) (x : A) :
    pull A (empty n) (sectionAt A n x) = x := by
  induction n with
  | zero =>
    have h : empty 0 = OrderHom.id := OrderHom.ext _ _ (funext fun i => Fin.elim0 i)
    rw [h, pull_id]
    rfl
  | succ n ih => exact (augment_name A n _).trans ih

/-- The assignment of the variables of the n-th polynomial presentation. -/
theorem augment_aeval (n : ℕ) :
    (MvPolynomial.aeval (R := k) (pull A (empty n)) :
      MvPolynomial (stage A n) k →ₐ[k] A) = pull A (empty (n+1)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.aeval_X]
  exact (augment_name A n i).symm

/-- The n-th simplicial algebra, presented over the common target A. -/
def generators (n : ℕ) : Generators k A (stage A n) where
  val := pull A (empty n)
  σ' := sectionAt A (n+1)
  aeval_val_σ' x := by rw [augment_aeval]; exact augment_section A (n+1) x
  algebra := (pull A (empty (n+1))).toAlgebra
  algebraMap_eq := by rw [augment_aeval]; rfl

/-- View the n-th polynomial presentation as an extension of A over k. -/
abbrev presentation (n : ℕ) := (generators A n).toExtension

variable {m n l : ℕ}

/-- All simplicial operators act over A. -/
def operator (f : Fin (m+1) →o Fin (n+1)) :
    (presentation A n).Hom (presentation A m) where
  toRingHom := (pull A f).toRingHom
  toRingHom_algebraMap x := (pull A f).commutes x
  algebraMap_toRingHom x := DFunLike.congr_fun (pull_empty A f) x

/-- Pullback along identity on extensions. -/
theorem operator_id (n : ℕ) :
    operator A (OrderHom.id : Fin (n+1) →o _) = .id _ := by
  apply Extension.Hom.ext
  exact congrArg AlgHom.toRingHom (pull_id A _)

/-- Composition on extensions has the contravariant order. -/
theorem operator_comp (f : Fin (m+1) →o Fin (n+1)) (g : Fin (n+1) →o Fin (l+1)) :
    operator A (g.comp f) = (operator A f).comp (operator A g) := by
  apply Extension.Hom.ext
  exact congrArg AlgHom.toRingHom (pull_comp A f g).symm

open Algebra.Extension AlgebraicTopology Simplicial

/-- Apply differentials and tensor over each polynomial algebra with A. -/
def forms : SimplicialObject (ModuleCat.{u} A) where
  obj i := ModuleCat.of A (presentation A i.unop.len).CotangentSpace
  map f := ModuleCat.ofHom (CotangentSpace.map (operator A f.unop.toOrderHom))
  map_id i := by
    change ModuleCat.ofHom (CotangentSpace.map (operator A (OrderHom.id :
      Fin (i.unop.len+1) →o _))) = _
    rw [operator_id, CotangentSpace.map_id]
    rfl
  map_comp f g := by
    change ModuleCat.ofHom (CotangentSpace.map
      (operator A (f.unop.toOrderHom.comp g.unop.toOrderHom))) = _
    rw [operator_comp, CotangentSpace.map_comp]
    rfl

/-- Every simplicial term before normalization is free over A. -/
theorem forms_free (n : ℕ) : Module.Free A ((forms A) _⦋n⦌) :=
  inferInstanceAs (Module.Free A (generators A n).toExtension.CotangentSpace)

/-- The full cotangent complex, with chain degree n in cohomological degree −n. -/
abbrev full : ChainComplex (ModuleCat.{u} A) ℕ :=
  (normalizedMooreComplex _).obj (forms A)

/-- The actual normalized terms of the full cotangent complex are projective. -/
theorem full_projective (n : ℕ) : Projective ((full A).X n) := by
  letI := forms_free A n
  exact normalized_projective (forms A) n

end SHIGURE.Cotangent
