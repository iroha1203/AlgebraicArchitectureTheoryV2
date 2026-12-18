import Formal.SHIGURE.Part4.DeformationsObstructions.LoopConjugation

/-! # Changing the vertex identifications in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory
variable {C : Type u} [Groupoid.{v} C] {P Q R S : C}

variable {P' Q' R' : C}

/-- An arrow read after identifying its two endpoints anew. -/
def reframe (i : P ⟶ P') (j : Q ⟶ Q') (f : Q ⟶ P) : Q' ⟶ P' :=
  inv j ≫ f ≫ i

/-- Only conjugation at the base vertex survives around the triangle. -/
theorem reframe_defect (i : P ⟶ P') (j : Q ⟶ Q') (k : R ⟶ R')
    (f : Q ⟶ P) (g : R ⟶ Q) (h : R ⟶ P) :
    defect (reframe i j f) (reframe j k g) (reframe i k h) =
      transport i (defect f g h) := by
  apply Aut.ext
  simp only [transport_hom,defect_hom,reframe,IsIso.inv_comp,IsIso.inv_inv,
    Category.assoc,IsIso.hom_inv_id_assoc]

/-- Given two parallel arrows there is a unique target automorphism
taking the first to the second. -/
def difference (f g : Q ⟶ P) : Aut P :=
  asIso (inv f ≫ g)

/-- Apply that automorphism to recover the second arrow. -/
theorem recover (f g : Q ⟶ P) : f ≫ (difference f g).hom = g :=
  IsIso.hom_inv_id_assoc f g

/-- Uniqueness of the target correction. -/
theorem unique (f : Q ⟶ P) (a : Aut P) :
    difference f (f ≫ a.hom) = a := by
  apply Aut.ext
  exact IsIso.inv_hom_id_assoc f _

end SHIGURE.Banded.Loop
