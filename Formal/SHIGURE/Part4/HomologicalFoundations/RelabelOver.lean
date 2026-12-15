import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelStage

/-! # Relabeling over the fixed target (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Third
variable {T U V : Tower A}

/-- After free extension, labels with the same image in A still
evaluate to the same element there. -/
theorem extend_over (g : T.Q → U.Q) (hg : ∀ x, U.aug (g x) = T.aug x) (n : ℕ) :
    (U.aug.comp (pull U.Q (empty (n+1)))).comp (extend g n) =
      T.aug.comp (pull T.Q (empty (n+1))) := by
  induction n with
  | zero =>
    apply name_ext
    intro x
    erw [AlgHom.comp_apply, extend_zero, AlgHom.comp_apply, AlgHom.comp_apply,
      augmentation_eval, augmentation_eval, evaluate_name, evaluate_name, hg]
  | succ n ih =>
    apply name_ext
    intro x
    erw [AlgHom.comp_apply, extend_succ, AlgHom.comp_apply, AlgHom.comp_apply,
      Cotangent.augment_name, Cotangent.augment_name]
    exact DFunLike.congr_fun ih x

/-- An augmentation-preserving function on labels gives a map of towers
in each unaugmented degree of the additional resolution. -/
def bySet (T U : Tower A) (g : T.Q → U.Q) (hg : ∀ x, U.aug (g x) = T.aug x)
    (n : ℕ) : layer T (n+1) ⟶ layer U (n+1) :=
  diag (extend g n) (DFunLike.congr_fun (extend_over (T := T) (U := U) g hg n))

/-- Substitution respects equality on the underlying labels. -/
theorem bySet_congr {g h : T.Q → U.Q} {hg : ∀ x, U.aug (g x) = T.aug x}
    {hh : ∀ x, U.aug (h x) = T.aug x} {n : ℕ} (e : ∀ x, g x = h x) :
    bySet T U g hg n = bySet T U h hh n := by
  obtain rfl := funext e
  rfl

/-- Substitution respects composition over A. -/
theorem bySet_comp {g : T.Q → U.Q} {hg : ∀ x, U.aug (g x) = T.aug x}
    {h : U.Q → V.Q} {hh : ∀ x, V.aug (h x) = U.aug x} {n : ℕ} :
    bySet T U g hg n ≫ bySet U V h hh n =
      bySet T V (h ∘ g) (fun x => (hh _).trans (hg x)) n := by
  apply Tower.Hom.ext <;> exact extend_comp g h n

/-- Identity on labels gives the identity tower map in every degree. -/
theorem bySet_id (T : Tower A) (n : ℕ) :
    bySet T T id (fun _ => rfl) n = 𝟙 (layer T (n+1)) := by
  apply Tower.Hom.ext <;> exact extend_id T.Q n

end SHIGURE.Transitivity.Relabel
