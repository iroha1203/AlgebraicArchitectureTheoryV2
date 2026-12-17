import Formal.SHIGURE.Part4.Ariadne.AffineExternalSpecialize
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockOperations

/-! # All reidentifications after specialization in Theorem 11.13

## Implementation notes

Full faithfulness of restoration lets us read the entire vertex array
between any two symbolic objects. The difference of their rows alone
would discard the stabilizer of each object.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open AffineTower Symbolic CategoryTheory
universe u v w t i r s l
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A))
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))
  (D : Layout K) [FiniteDimensional k A] (fin : K.IsFinite)
  {J : Type l} (U : J → Closed K) (O : J → Set (Edge V))
  (p : locus M d K c D.P)
  (outside : ∀ i j, j ≠ i → (U j).edges ⊆ O i)
  (cover : Closed.Covers U)
  (S : Set D.Candidate)

/-- Theorem 11.11 API. On the closed cover retaining all shared edges,
the two strict inverse laws give full faithfulness of restoration. -/
def restoreEquivalence :
    Family (plans L M d K c D fin U O p) p.val S ≌ Repair (realize L M d K c D.P p) D S :=
  CategoryTheory.Equivalence.mk (restoreRepair L M d K c D fin U O p outside cover S)
    (storeRepair L M d K c D fin U O p outside S)
    (eqToIso (restore_store L M d K c D fin U O p outside cover S).symm)
    (eqToIso (store_restore L M d K c D fin U O p outside cover S))

variable (a b : Family (plans L M d K c D fin U O p) p.val S)

/-- Theorems 11.11 and 11.13. At any admissible parameter the moves
of the evaluated tables recover all symbolic arrows between the given
objects, including all automorphisms when the objects coincide. -/
def familyMoves :
    (a ⟶ b) ≃ Moves (table ∘ ref M d p.val) K D
      (familyRows L M d K c D fin U O p outside cover S a).val
      (familyRows L M d K c D fin U O p outside cover S b).val :=
  let F := restoreRepair L M d K c D fin U O p outside cover S
  let E := restoreEquivalence L M d K c D fin U O p outside cover S
  (E.fullyFaithfulFunctor.homEquiv (X := a) (Y := b)).trans
    (moveEquiv L (ref M d p.val) K (compareAt p.val K c)
      ((align_iff M d p.val K).mpr (aligned M d K c D.P p)) D S (F.obj a) (F.obj b))

/-- Theorem 11.13 API for `familyMoves`. At every occurrence the table
entry is the vector of the local symbolic vertex label of Theorem 11.11. -/
theorem familyMoves_vertex (f : a ⟶ b) (j : J) (x : (U j).vertices) :
    (familyMoves L M d K c D fin U O p outside cover S a b f).val x.val =
      label L (ref M d p.val) x.val
        (storedLabel (a := a) (b := b) (plans L M d K c D fin U O p) p.val f j x) :=
  congrArg (label L (ref M d p.val) x.val)
    (restore_vertex L M d K c D fin U O p outside cover (a := a) (b := b) f j x)

/-- Theorem 11.13 API for `familyMoves`. The restored arrow translates
the original space by the computed vector at each vertex. -/
theorem familyMoves_action (f : a ⟶ b) (x : V) :
    arrow (((restoreRepair L M d K c D fin U O p outside cover S).map f).app x) =
      shift k ((familyMoves L M d K c D fin U O p outside cover S a b f).val x) :=
  reident_action L (ref M d p.val) K (compareAt p.val K c)
    ((align_iff M d p.val K).mpr (aligned M d K c D.P p))
    ((restoreRepair L M d K c D fin U O p outside cover S).map f) x

end SHIGURE.Ariadne.AffineFamily
