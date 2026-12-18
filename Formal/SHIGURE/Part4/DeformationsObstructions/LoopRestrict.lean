import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNames

/-! # Restriction of native model isomorphisms in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))
  {A B E : Region (patches c)} {i j k : Tag (Core (Models U)) B}

/-- Transport both arrows along the canonical comparisons of successive reducts. -/
def restrict (h : A ≤ B) (f : model c p i ⟶ model c p j) :
    model c p (narrow h i) ⟶ model c p (narrow h j) :=
  .mk {
    hom := Inclusion.pull (modelPresheaf P) (h := available c i) (k := available c j)
      (A := chosen c p i.val) (B := chosen c p j.val) f.iso.hom (smaller c h)
    inv := Inclusion.pull (modelPresheaf P) (h := available c j) (k := available c i)
      (A := chosen c p j.val) (B := chosen c p i.val) f.iso.inv (smaller c h)
    hom_inv_id := by
      rw [← Inclusion.pull_comp, f.iso.hom_inv_id]
      exact Inclusion.pull_id (modelPresheaf P) (h := available c i)
        (A := chosen c p i.val) (smaller c h)
    inv_hom_id := by
      rw [← Inclusion.pull_comp, f.iso.inv_hom_id]
      exact Inclusion.pull_id (modelPresheaf P) (h := available c j)
        (A := chosen c p j.val) (smaller c h) }

/-- Reading a restricted isomorphism gives exactly Chapter 10's pull. -/
theorem restrict_hom (h : A ≤ B) (f : model c p i ⟶ model c p j) :
    (restrict c p h f).iso.hom =
      Inclusion.pull (modelPresheaf P) (h := available c i) (k := available c j)
        (A := chosen c p i.val) (B := chosen c p j.val) f.iso.hom (smaller c h) := rfl

/-- In model categories the transport uses precisely the two comparisons
of iterated reducts, also when the source and target contexts differ. -/
theorem pull_eq {X Y V W : DeclarationContext P} {a : V ≤ X} {b : V ≤ Y}
    {x : Models X} {y : Models Y} (f : x.restrict a ⟶ y.restrict b) (d : W ≤ V) :
    Inclusion.pull (modelPresheaf P) (h := a) (k := b) (A := x) (B := y) f d =
      eqToHom (x.restrict_comp a d).symm ≫ (res d).map f ≫ eqToHom (y.restrict_comp b d) :=
  rfl

end Native

end SHIGURE.Banded.Loop
