import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLayer

/-! # Horizontal contraction of the variables of relative forms (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Variables in the (j+1)-st free algebra over the (n+1)-st stage of B. -/
abbrev labels (j n : ℕ) := (stage (target f (n+1)) j : Type u)

/-- Horizontal faces on the actual labels in the double resolution. -/
def labelFace (j n i : ℕ) : labels f j (n+1) → labels f j n :=
  horizontal f (SimplexCategory.δ (⟨min i (n+1), by omega⟩ : Fin (n+2))).toOrderHom j

/-- The map to labels in the resolution over B itself. -/
def labelAug (j n : ℕ) : labels f j n → stage (target f 0) j :=
  horizontal f (empty (n+1)) j

/-- The horizontal augmentation contracts on the sets of variables at every
vertical degree. No polynomial stage is assumed to be flat over its target. -/
def horizontalRetraction : ∀ j, Retraction (labelFace f j) (labelAug f j)
  | 0 => constant A
  | j+1 => nextLayer B (labelFace f j) (horizontalRetraction j)

/-- The actual horizontal endomorphisms to use in the alternating
face comparison on the free module of relative forms. -/
theorem horizontal_path (j : ℕ) : Path (labelFace f j) (fun _ => id)
    (fun n => (horizontalRetraction f j).s n ∘ labelAug f j n) :=
  (horizontalRetraction f j).path

end SHIGURE.Transitivity.Prism
