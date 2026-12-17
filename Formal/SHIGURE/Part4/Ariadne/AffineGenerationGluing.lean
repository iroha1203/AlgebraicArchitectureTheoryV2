import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery
import Formal.SHIGURE.Part4.Ariadne.PatchGluing
import Formal.SHIGURE.Part4.Ariadne.BinaryEssential

/-! # Recovering affine rows from local data in Theorem 11.13 -/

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

universe l
local notation "H" => frame L R K c align
local notation "E" => repairRows L R K c align D Set.univ

/-- Theorem 11.6. Strictly matching local operations recover a
unique global row, with no implicit choice of representatives. -/
theorem glue_rows {J : Type l} (U : J → Closed K) (cover : Closed.Covers U)
    (p : ∀ i, LocalRepair H D.P (U i))
    (agree : ∀ i j, (p i).restrict ((U i).inter_left (U j)) =
      (p j).restrict ((U i).inter_right (U j))) :
    ∃! a : Rows (table ∘ R) K c D Set.univ, ∀ i, LocalRepair.ofGlobal ((E).symm a) (U i) = p i := by
  obtain ⟨x,hx,unique⟩ := Patch.glue_repairs D U cover p agree
  refine ⟨E x, ?_, fun a ha => (E).symm.injective ?_⟩
  · intro i
    rw [(E).symm_apply_apply]
    exact hx i
  · rw [(E).symm_apply_apply]
    exact unique _ ha

variable (U W : Closed K) (cover : Closed.Covers (Mayer.pieces U W))

include cover in
/-- For gluing up to reidentification, every datum in the homotopy
pullback is isomorphic to the restriction of an affine row. -/
theorem row_essential (p : Binary.Overlap H D.P U W) :
    ∃ a : Rows (table ∘ R) K c D Set.univ,
      Nonempty ((Binary.split H D U W).obj ((E).symm a) ≅ p) := by
  let F := Binary.equivalence H D U W cover
  refine ⟨E (F.inverse.obj p), ?_⟩
  rw [(E).symm_apply_apply]
  exact ⟨F.counitIso.app p⟩

/-- At the same time every arrow of the pullback is recovered
by exactly one vector family on the original vertices. -/
def overlapMoves (a b : Rows (table ∘ R) K c D Set.univ) :
    ((Binary.split H D U W).obj ((E).symm a) ⟶ (Binary.split H D U W).obj ((E).symm b)) ≃
      Moves (table ∘ R) K D a.val b.val :=
  ((Binary.equivalence H D U W cover).fullyFaithfulFunctor.homEquiv).symm.trans
    (rowHom L R K c align D Set.univ a b)

end SHIGURE.Ariadne.AffineTower
