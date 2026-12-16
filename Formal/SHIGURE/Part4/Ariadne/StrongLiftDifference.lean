import Formal.SHIGURE.Part4.Ariadne.StrongLiftFactor

/-! # Comparing two actual strong edges in Setting 11.1

## Implementation notes

Both arrows factor through one another over the identity. Cancellation
in the relevant hom fibers gives the two inverse laws, without requiring
the edges themselves to be invertible.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t i j
variable {E : Type u} [Category.{v} E] {B : Type w} [Category.{t} B]
  {D : Type i} [Category.{j} D] {X Y Z : E}

namespace Strong
variable {F : E ⥤ B} {l r : X ⟶ Y}

/-- Two strong lifts with the same image differ by a unique vertical
automorphism of the target. -/
theorem difference (hl : Strong F l) (hr : Strong F r) (e : F.map l = F.map r) :
    ∃! a : Vertical F Y, l ≫ arrow a = r := by
  obtain ⟨f, ⟨hf, fl⟩, uniq⟩ := factor hl r (𝟙 _) (by rw [Category.comp_id, e])
  obtain ⟨g, ⟨hg, gr⟩, _⟩ := factor hr l (𝟙 _) (by rw [Category.comp_id, e])
  have fg : f ≫ g = 𝟙 Y := cancel hl (by simp [hf, hg])
    (by rw [← Category.assoc, fl, gr, Category.comp_id])
  have gf : g ≫ f = 𝟙 Y := cancel hr (by simp [hf, hg])
    (by rw [← Category.assoc, gr, fl, Category.comp_id])
  let a : Aut Y := ⟨f, g, fg, gf⟩
  have ha : F.mapAut Y a = 1 := Aut.ext hf
  refine ⟨⟨a, ha⟩, fl, fun b hb => ?_⟩
  exact arrow_injective (uniq (arrow b) ⟨map_arrow b, hb⟩)

/-- In the tower of Setting 11.1, a strong edge over the composite
whose first projection is strong over the second is strong over the
first projection itself. This gives the smaller kernel in (11.1). -/
theorem first {p : E ⥤ B} {q : B ⥤ D}
    (hl : Strong (p ⋙ q) l) (hp : Strong q (p.map l)) :
    Strong p l := by
  refine { universal_property' := ?_ }
  intro Z u g hg
  have e := (IsHomLift.eq_of_isHomLift p (p.map l ≫ u) g).symm
  obtain ⟨a, ⟨ha, al⟩, uniq⟩ := factor hl g (q.map u)
    (by change q.map (p.map g) = q.map (p.map l) ≫ q.map u; rw [e, q.map_comp])
  have h : p.map a = u := cancel hp ha (by rw [← p.map_comp, al, e])
  refine ⟨a, ⟨by rw [← h]; infer_instance, al⟩, ?_⟩
  rintro b ⟨hb, bl⟩
  exact uniq b ⟨congrArg q.map (IsHomLift.eq_of_isHomLift p u b).symm, bl⟩

/-- The comparison of lifts with equal core belongs to the projection kernel. -/
theorem kernel_difference {p : E ⥤ B} {q : B ⥤ D}
    (hl : Strong (p ⋙ q) l) (hr : Strong (p ⋙ q) r)
    (hp : Strong q (p.map l)) (e : p.map l = p.map r) :
    ∃! a : Vertical p Y, l ≫ arrow a = r :=
  difference (first hl hp) (first hr (e ▸ hp)) e

end Strong
end SHIGURE.Ariadne
