import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionConditions

/-! # A common cone for a finite set of equations in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Limits
variable {J : Type u} [Category.{w} J] (F : J ⥤ Type v)

open IsCofiltered

/-- Put only the finitely constrained coordinates under one cone.
No surjectivity or finite bound on the number of elements is needed. -/
theorem finite_intersection [IsCofiltered J] [h : ∀ i, Nonempty (F.obj i)]
    (H : Finset (Edge J)) : (⋂ e ∈ H, condition F e).Nonempty := by
  classical
  let O := H.image (fun e => e.1) ∪ H.image (fun e => e.2.1)
  have left (e : H) : e.val.1 ∈ O :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.property)
  have right (e : H) : e.val.2.1 ∈ O :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.property)
  let mark (e : H) : Σ' (i j : J) (_ : i ∈ O) (_ : j ∈ O), i ⟶ j :=
    ⟨e.val.1,e.val.2.1,left e,right e,e.val.2.2⟩
  let M := H.attach.image mark
  obtain ⟨u⟩ := h (IsCofiltered.inf O M)
  let x (i : J) : F.obj i := if a : i ∈ O then F.map (infTo O M a) u else (h i).some
  refine ⟨x,(conditions_iff F H x).mpr ?_⟩
  intro e he
  let d : H := ⟨e,he⟩
  have hm : mark d ∈ M := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have eq := infTo_commutes O M (left d) (right d) hm
  dsimp only [x]
  rw [dif_pos (left d),dif_pos (right d)]
  change (F.map (infTo O M (left d)) ≫ F.map d.val.2.2) u = _
  rw [← F.map_comp,eq]

end SHIGURE.Solutions
