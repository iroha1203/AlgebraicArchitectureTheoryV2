import Formal.SHIGURE.Part4.Ariadne.AffineRealObjects
import Formal.SHIGURE.Part4.Ariadne.AffineRealMoves
import Formal.SHIGURE.Part4.Ariadne.AffineLawReident

/-! # Theorem 11.13 on every pair of input rows -/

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

/-- Read the arrows in table coordinates for rows chosen before
any actual repair has been constructed. -/
def rowHom (a b : Rows (table ∘ R) K c D S) :
    ((repairRows L R K c align D S).symm a ⟶ (repairRows L R K c align D S).symm b) ≃
      Moves (table ∘ R) K D a.val b.val := by
  let E := repairRows L R K c align D S
  refine (moveEquiv L R K c align D S (E.symm a) (E.symm b)).trans ?_
  change Moves (table ∘ R) K D (E (E.symm a)).val (E (E.symm b)).val ≃ _
  rw [E.apply_symm_apply, E.apply_symm_apply]

/-- Every table label gives the actual translation at that vertex. -/
theorem move_action (P Q : Repair (frame L R K c align) D S)
    (b : Moves (table ∘ R) K D (repairRows L R K c align D S P).val
      (repairRows L R K c align D S Q).val) (x : V) :
    arrow (((moveEquiv L R K c align D S P Q).symm b).app x) = shift k (b.val x) := by
  rw [reident_action L R K c align]
  exact congrArg (shift k) (congrArg (fun t => t.val x)
    ((moveEquiv L R K c align D S P Q).apply_symm_apply b))

/-- Composition uses addition of all vertex labels, including
those belonging to stabilizers with zero differential. -/
theorem move_comp {P Q W : Repair (frame L R K c align) D S} (f : P ⟶ Q) (g : Q ⟶ W) :
    (moveEquiv L R K c align D S P W (f ≫ g)).val =
      (moveEquiv L R K c align D S P Q f).val + (moveEquiv L R K c align D S Q W g).val := by
  rw [moveEquiv_apply, moveEquiv_apply, moveEquiv_apply, Reident.vertex_comp, map_add]

end SHIGURE.Ariadne.AffineTower
