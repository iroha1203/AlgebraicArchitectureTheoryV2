import Formal.SHIGURE.Part4.Ariadne.AffineRealObjects
import Formal.SHIGURE.Part4.Ariadne.AffineBasisScript
import Formal.SHIGURE.Part4.Ariadne.ClassifyObstruction
import Formal.SHIGURE.Part4.Ariadne.TransversalMinimal

/-! # Obstruction and dual tests from affine tables in Theorem 11.13 -/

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

variable (fixed : ∀ f ∈ D.P.faces, faceDefect (table ∘ R) K c f = 0)
  (paste : ∀ g, replay (table ∘ R) K c (K.upper g) = replay (table ∘ R) K c (K.lower g))

/-- Theorem 11.5 applied directly to table input. The actual
three-cell test supplies coherence, and evaluating fixed faces
supplies the hypotheses defining the relative obstruction. -/
theorem rows_obstruction :
    Nonempty (Rows (table ∘ R) K c D S) ↔
      D.obstruction S (frame L R K c align)
        ((fixed_iff_faceDefect_eq_zero L R K c align D.P).mpr fixed)
        ((coherent_iff_replay L R K c align).mpr paste) = 0 :=
  (repairRows L R K c align D S).symm.nonempty_congr.trans
    (D.repair_iff (frame L R K c align) S _ _)

variable (fin : K.IsFinite)
include fin

/-- Theorem 11.8 applied to the same rows, including the case
where the initial demand is zero and no witness is present. -/
theorem rows_transversal :
    Nonempty (Rows (table ∘ R) K c D S) ↔
      S ∈ Transversal.transversals (Transversal.family k D (selection L R) (scalar L R)
        ((fixed_iff_faceDefect_eq_zero L R K c align D.P).mpr fixed)) :=
  (repairRows L R K c align D S).symm.nonempty_congr.trans
    (Transversal.repair_iff k D (selection L R) (scalar L R) _ fin S)

/-- This is inclusion-minimality among the solvable primitive
equations as the permission set varies, over an arbitrary field. -/
theorem rows_minimal :
    Minimal (fun U => Nonempty (Rows (table ∘ R) K c D U)) S ↔
      Minimal (fun U => U ∈ Transversal.transversals (Transversal.family k D (selection L R)
        (scalar L R) ((fixed_iff_faceDefect_eq_zero L R K c align D.P).mpr fixed))) S := by
  have eq := funext fun U => propext (rows_transversal L R K c align D U fixed fin)
  rw [eq]

end SHIGURE.Ariadne.AffineTower
