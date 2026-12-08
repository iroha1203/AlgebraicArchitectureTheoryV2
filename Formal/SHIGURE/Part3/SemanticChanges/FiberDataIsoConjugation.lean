import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport

/-!
The actual data-changing model comparisons transport every map of a strict
fiber by conjugation. The target fixedness follows from the reduct squares.

## Implementation notes

Use the strict fiber over a named datum. Conjugation by actual object comparisons makes the
resulting arrows satisfy the strict fiber equation. Using the ambient model isomorphisms
alone would omit that equation.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
  (p : C ⥤ D) {d d' : D} (e : d ≅ d')
  (lift : ∀ A : p.Fiber d, Σ A' : p.Fiber d',
    {u : A.val ≅ A'.val //
      p.map u.hom ≫ eqToHom A'.property = eqToHom A.property ≫ e.hom})

/-- Conjugating the original fiber arrow gives a map fixed by the same target datum. -/
private theorem conjugate_fixes {A B : p.Fiber d} (h : A ⟶ B) :
    Fixes p (lift A).1 (lift B).1
      ((lift A).2.val.inv ≫ h.val ≫ (lift B).2.val.hom) := by
  let u := p.mapIso (lift A).2.val
  let v := p.mapIso (lift B).2.val
  have hu : u.hom ≫ eqToHom (lift A).1.property = eqToHom A.property ≫ e.hom :=
    (lift A).2.property
  have hv : v.hom ≫ eqToHom (lift B).1.property = eqToHom B.property ≫ e.hom :=
    (lift B).2.property
  have hh : p.map h.val ≫ eqToHom B.property = eqToHom A.property :=
    (fixes_iff p A B h.val).2 h.property
  change p.map ((lift A).2.val.inv ≫ h.val ≫ (lift B).2.val.hom) ≫
    eqToHom (lift B).1.property = eqToHom (lift A).1.property
  simp only [Functor.map_comp, Category.assoc]
  change u.inv ≫ p.map h.val ≫ v.hom ≫ eqToHom (lift B).1.property =
    eqToHom (lift A).1.property
  rw [hv, ← Category.assoc (p.map h.val), hh]
  exact (congrArg (fun g : p.obj A.val ⟶ d' => u.inv ≫ g) hu.symm).trans
    (Iso.inv_hom_id_assoc u _)

/-- A concrete model comparison above the data iso extends to a functor on all
maps by conjugation. -/
def conjugateFiberMaps : p.Fiber d ⥤ p.Fiber d' where
  obj A := (lift A).1
  map := by
    intro A B h
    let f := (lift A).2.val.inv ≫ h.val ≫ (lift B).2.val.hom
    exact ⟨f, (fixes_iff p (lift A).1 (lift B).1 f).1 (conjugate_fixes p e lift h)⟩
  map_id A := by
    apply Subtype.ext
    change (lift A).2.val.inv ≫ 𝟙 A.val ≫ (lift A).2.val.hom = 𝟙 _
    simp only [Category.id_comp, Iso.inv_hom_id]
  map_comp := by
    intro A B X f g
    apply Subtype.ext
    change (lift A).2.val.inv ≫ (f.val ≫ g.val) ≫ (lift X).2.val.hom =
      ((lift A).2.val.inv ≫ f.val ≫ (lift B).2.val.hom) ≫
        ((lift B).2.val.inv ≫ g.val ≫ (lift X).2.val.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The actual comparison is natural after inclusion of both fibers in the
native model category. -/
def conjugateFiberInclusion :
    Functor.Fiber.fiberInclusion ≅ conjugateFiberMaps p e lift ⋙ Functor.Fiber.fiberInclusion :=
  NatIso.ofComponents (fun A => (lift A).2.val) (by
    intro A B h
    change h.val ≫ (lift B).2.val.hom =
      (lift A).2.val.hom ≫ (lift A).2.val.inv ≫ h.val ≫ (lift B).2.val.hom
    rw [Iso.hom_inv_id_assoc])

end SHIGURE.SemanticChanges.NativeFixedReduct
