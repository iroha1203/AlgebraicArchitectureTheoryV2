import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeStructure

/-!
# Preservation of partial operations under retyping in Theorem 10.3

## Implementation notes

`Pass` abbreviates the two clauses of `SheafDecl.partialOp` for arbitrary input
and output maps. This lets us compose a map of declarations with the tuple
identifications, which need not themselves arise from maps in a single context.
-/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Copying SheafDecl

universe u
variable {B : Scheme.{u}} {X X' Y Y' Z W : ZariskiSheaf B}

/-- In Setting 10.1 the input map must carry the specified domain into the
target domain, and the value square uses its restriction to that domain. -/
abbrev Pass (p : PartialValue X Z) (q : PartialValue Y W) (m : X ⟶ Y) (o : Z ⟶ W) : Prop :=
  ∃ h : p.domain.carrier ≤ (q.domain.preimage m).carrier,
    p.value ≫ o = SheafPredicate.mapAlong m h ≫ q.value

/-- Compose two preservation squares for `Pass` by restricting the composite
to the original domain, as required for the identifications in Theorem 10.3. -/
theorem Pass.comp {T R : ZariskiSheaf B} {p : PartialValue X Z} {q : PartialValue Y W}
    {r : PartialValue T R} {m : X ⟶ Y} {n : Y ⟶ T} {o : Z ⟶ W} {v : W ⟶ R}
    (a : Pass p q m o) (b : Pass q r n v) : Pass p r (m ≫ n) (o ≫ v) := by
  obtain ⟨hp, he⟩ := a
  obtain ⟨hq, hf⟩ := b
  refine ⟨SheafPredicate.respects_comp hp hq, ?_⟩
  rw [SheafPredicate.mapAlong_comp hp hq, ← Category.assoc, he, Category.assoc, hf,
    Category.assoc]

/-- In Theorem 10.3 the naturality square for the input tuples transports
`Pass` in both directions. The output sort is unchanged by retyping. -/
theorem partial_iff (i : X ≅ X') (j : Y ≅ Y') (m : X ⟶ Y) (n : X' ⟶ Y')
    (h : i.hom ≫ n = m ≫ j.hom) (p : PartialValue X Z) (q : PartialValue Y W)
    (o : Z ⟶ W) :
    Pass p q m o ↔ Pass (movePartial i (Iso.refl _) p) (movePartial j (Iso.refl _) q) n o := by
  constructor
  · intro hm
    have hi : Pass (movePartial i (Iso.refl Z) p) p i.inv (𝟙 Z) :=
      movePartial_backward i (Iso.refl Z) p
    have hj : Pass q (movePartial j (Iso.refl W) q) j.hom (𝟙 W) :=
      movePartial_forward j (Iso.refl W) q
    have e : i.inv ≫ m ≫ j.hom = n := by rw [← h, i.inv_hom_id_assoc]
    simpa only [e, Category.id_comp, Category.comp_id] using Pass.comp hi (Pass.comp hm hj)
  · intro hn
    have hi : Pass p (movePartial i (Iso.refl Z) p) i.hom (𝟙 Z) :=
      movePartial_forward i (Iso.refl Z) p
    have hj : Pass (movePartial j (Iso.refl W) q) q j.inv (𝟙 W) :=
      movePartial_backward j (Iso.refl W) q
    have e : i.hom ≫ n ≫ j.inv = m := by
      rw [← Category.assoc, h, Category.assoc, j.hom_inv_id, Category.comp_id]
    simpa only [e, Category.id_comp, Category.comp_id] using Pass.comp hi (Pass.comp hn hj)

end SHIGURE.SheafBridge
