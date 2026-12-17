import Formal.SHIGURE.Part4.Ariadne.AffineRealData
import Formal.SHIGURE.Part4.Ariadne.AffineDiffRelative
import Formal.SHIGURE.Part4.Ariadne.RepairEquivalence

/-! # Recovering affine reidentifications from tables in Theorem 11.13

## Implementation notes

Keep the whole vertex array because different translations can have
the same differential. The two endpoint repairs supply the support
condition on that differential, even on forbidden edges.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)
  (P Q : Repair (frame L R K c align) D S)

/-- Theorem 11.13. The table test for a move detects precisely
the relative vertex condition and the change of coordinates in Theorem 11.5. -/
theorem move_test_iff (a : (selection L R).C0) :
    (a ∈ D.P.rel0 (selection L R) ∧ Q.coord = P.coord + (selection L R).d0 a) ↔
      (∀ x ∈ D.P.vertices, arrays L R id a x = 0) ∧
      arrays L R (fun e : Edge V => e.2.1) Q.coord =
        arrays L R (fun e : Edge V => e.2.1) P.coord +
          vertexTest (table ∘ R) (arrays L R id a) := by
  refine and_congr (arrays_fixed_iff L R id D.P.vertices a) ?_
  rw [show table ∘ R = fun d x => R d x from rfl, vertex_labels]
  rw [← (arrays L R (fun e : Edge V => e.2.1)).injective.eq_iff, map_add]

/-- Theorem 11.13. The vertex labels computed from the reference
tables recover every arrow between two repairs, including stabilizers. -/
def moveEquiv : (P ⟶ Q) ≃ Moves (table ∘ R) K D
    (arrays L R (fun e : Edge V => e.2.1) P.coord)
    (arrays L R (fun e : Edge V => e.2.1) Q.coord) where
  toFun f := ⟨arrays L R id f.vertex,
    (move_test_iff L R K c align D S P Q f.vertex).mp ⟨f.relative, f.difference⟩⟩
  invFun b := by
    let a := (arrays L R id).symm b.val
    have h := (move_test_iff L R K c align D S P Q a).mpr (by
      rw [show arrays L R id a = b.val from (arrays L R id).apply_symm_apply b.val]
      exact b.property)
    have ha := D.mem_C0_of_difference (selection L R) ⟨a, h.1⟩ P.solve.h Q.solve.h h.2
    exact (reidentEquiv P Q).symm ⟨⟨a, ha⟩, Subtype.ext h.2⟩
  left_inv f := by
    apply (reidentEquiv P Q).injective
    rw [Equiv.apply_symm_apply]
    apply Translation.ext
    apply Subtype.ext
    change (arrays L R id).symm (arrays L R id f.vertex) = f.vertex
    exact LinearEquiv.symm_apply_apply _ _
  right_inv b := by
    apply Subtype.ext
    change arrays L R id ((arrays L R id).symm b.val) = b.val
    exact LinearEquiv.apply_symm_apply _ _

/-- Theorem 11.13 API. Read the translation at each actual vertex. -/
theorem moveEquiv_apply (f : P ⟶ Q) :
    (moveEquiv L R K c align D S P Q f).val = arrays L R id f.vertex := rfl

/-- Theorem 11.13 API. The recovered arrow uses the full input cochain. -/
theorem moveEquiv_symm_vertex (b : Moves (table ∘ R) K D
    (arrays L R (fun e : Edge V => e.2.1) P.coord)
    (arrays L R (fun e : Edge V => e.2.1) Q.coord)) :
    ((moveEquiv L R K c align D S P Q).symm b).vertex =
      (arrays L R id).symm b.val := rfl

end SHIGURE.Ariadne.AffineTower
