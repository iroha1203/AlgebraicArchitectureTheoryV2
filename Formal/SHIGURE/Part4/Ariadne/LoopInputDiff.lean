import Formal.SHIGURE.Part4.Ariadne.LoopInputOps

/-! # Defect and both relative differentials of Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

/-- The prescribed translation remains after both words evaluate to the identity. -/
theorem defect (i : cells.F) :
    faceDefect (table ∘ ops) cells (fun _ => -1) i = -1 := by
  change -1 + -(-(0 : F)) - 0 = -1
  simp

/-- Since the vertex is fixed, no nonzero label can occur. -/
theorem degree_zero (v : SingleObj Name → F) (hv : ∀ x ∈ design.P.vertices, v x = 0) :
    v = 0 ∧ vertexTest (table ∘ ops) v = 0 := by
  have h : v = 0 := funext fun x => hv x trivial
  refine ⟨h, ?_⟩
  subst v
  funext d
  change 0 - (table (ops d) 0 - table (ops d) 0) = 0
  rw [sub_self,sub_zero]

/-- The same h occurs twice with opposite coefficients. -/
theorem degree_one (h z : F) (i : cells.F) :
    edgeTest (table ∘ ops) cells (values h z) i = z := by
  change -(-(0 : F) - -0 + h) - -0 + h - 0 + z - 0 = z
  abel

/-- The face equation forces precisely the candidate shift one. -/
theorem face_iff (a : Edge (SingleObj Name) → F) :
    edgeTest (table ∘ ops) cells a = -faceDefect (table ∘ ops) cells (fun _ => -1) ↔
    a (loop .b) = 1 := by
  have eq (i : cells.F) : edgeTest (table ∘ ops) cells a i = a (loop .b) := by
    simpa only [values_read] using degree_one (a (loop .a)) (a (loop .b)) i
  simp only [funext_iff, eq, Pi.neg_apply, defect, neg_neg]
  exact ⟨fun h => h (),fun h _ => h⟩

end SHIGURE.Ariadne.DoubleLoop
