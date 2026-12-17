import Formal.SHIGURE.Part4.Ariadne.AffineRealData
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # Reading the relative affine equation of Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)

/-- Zero labels in the original projection kernels detect both
fixed and forbidden edges, with no assumptions on the other edges. -/
theorem row_support (b : (selection L R).C1) :
    b ∈ D.C1 (selection L R) S ↔
      (∀ d ∈ D.P.edges, arrays L R (fun e : Edge V => e.2.1) b d = 0) ∧
      ∀ d : D.Candidate, d ∉ S → arrays L R (fun e : Edge V => e.2.1) b d.val = 0 := by
  rw [Layout.mem_C1]
  simp only [arrays_apply, map_eq_zero_iff _ (label L R _).injective]
  exact and_congr ⟨fun h d hd => congrFun
    (show D.P.cut1 (selection L R) b = 0 from h) ⟨d, hd⟩,
    fun h => funext fun d => h d.val d.property⟩ Iff.rfl

/-- The two path evaluations and the specified translation give
exactly the signed equation in the actual face kernels. -/
theorem row_equation (b : (selection L R).C1) :
    (selection L R).d1 K b = -(frame L R K c align).delta ↔
      edgeTest (table ∘ R) K (arrays L R (fun e : Edge V => e.2.1) b) =
        -faceDefect (table ∘ R) K c := by
  have hd : faceDefect (table ∘ R) K c = arrays L R K.tgt (frame L R K c align).delta :=
    funext (faceDefect_table L R K c align)
  rw [hd, show table ∘ R = fun d x => R d x from rfl, edge_labels]
  rw [← (arrays L R K.tgt).injective.eq_iff, map_neg]

end SHIGURE.Ariadne.AffineTower
