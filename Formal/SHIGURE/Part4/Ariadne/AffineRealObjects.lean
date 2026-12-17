import Formal.SHIGURE.Part4.Ariadne.AffineRealTests
import Formal.SHIGURE.Part4.Ariadne.AffineLawRepair

/-! # All actual repairs from affine rows in Theorem 11.13 -/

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

/-- Encode and restore every relative solution by evaluating only
the primitive reference operations and the given face translations. -/
def solutionRows :
    Solution (frame L R K c align) D S ≃ Rows (table ∘ R) K c D S where
  toFun p := by
    have supp := (row_support L R K D S _).mp p.h.property
    exact ⟨arrays L R (fun e : Edge V => e.2.1) p.h.val, supp.1, supp.2,
      (row_equation L R K c align _).mp p.equation⟩
  invFun a := by
    let b := (arrays L R (fun e : Edge V => e.2.1)).symm a.val
    have he : arrays L R (fun e : Edge V => e.2.1) b = a.val := LinearEquiv.apply_symm_apply _ _
    refine ⟨⟨b, (row_support L R K D S b).mpr ?_⟩,
      (row_equation L R K c align b).mpr ?_⟩
    · rw [he]
      exact ⟨a.property.1, a.property.2.1⟩
    · rw [he]
      exact a.property.2.2
  left_inv p := Solution.ext (Subtype.ext (LinearEquiv.symm_apply_apply _ _))
  right_inv a := Subtype.ext (LinearEquiv.apply_symm_apply _ _)

/-- Theorem 11.13. The rows enumerate all actual lifts and operations,
even if the original operations differ from the reference operations. -/
def repairRows : Repair (frame L R K c align) D S ≃ Rows (table ∘ R) K c D S :=
  (repairEquiv _ _ _).trans (solutionRows L R K c align D S)

/-- Read an edge label directly by two evaluations at zero. -/
theorem row_value (p : Repair (frame L R K c align) D S) (e : Edge V) :
    (repairRows L R K c align D S p).val e =
      (show A ≃ᵃ[k] A from p.op e) 0 - R e 0 :=
  repair_coord L R K c align p e

/-- The restored operation is precisely translation after evaluation
of the original reference table, on every input of the space. -/
theorem row_restore (a : Rows (table ∘ R) K c D S) (e : Edge V) (x : A) :
    (show A ≃ᵃ[k] A from ((repairRows L R K c align D S).symm a).op e) x =
      R e x + a.val e := by
  rw [repair_apply L R K c align, ← evaluate]
  exact congrArg (R e x + ·) (congrArg (fun b => b.val e)
    ((repairRows L R K c align D S).apply_symm_apply a))

end SHIGURE.Ariadne.AffineTower
