import Formal.SHIGURE.Part4.DeformationsObstructions.SiteReindex
import Mathlib.Data.Fin.SuccPred

/-! # The two face composites with their target tuples in Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
namespace Nerve
variable {U} (N : Nerve U)


/-- Delete the indicated position from a tuple, even if it occurs twice. -/
def face (s : Fin (n+2) → I) (i : Fin (n+2)) : Fin (n+1) → I := s ∘ i.succAbove

/-- The associated morphism over W. -/
def omitAt (s : Fin (n+2) → I) (i : Fin (n+2)) :
    N.obj s ⟶ N.obj (face s i) := N.reindex s i.succAbove

/-- Projecting after omission picks the corresponding position. -/
theorem omitAt_proj (s : Fin (n+2) → I) (i : Fin (n+2)) (j : Fin (n+1)) :
    N.omitAt s i ≫ N.proj (face s i) j = N.proj s (i.succAbove j) :=
  N.reindex_proj s i.succAbove j

/-- The target tuple and the map to its fiber product agree simultaneously.
This form supports evaluation of a dependent family of sections. -/
theorem twice (s : Fin (n+3) → I) (i : Fin (n+3)) (j : Fin (n+2)) :
    (⟨face (face s (i.succAbove j)) (j.predAbove i),
      N.omitAt s (i.succAbove j) ≫ N.omitAt (face s (i.succAbove j)) (j.predAbove i)⟩ :
        Σ t : Fin (n+1) → I, N.obj s ⟶ N.obj t) =
    ⟨face (face s i) j,N.omitAt s i ≫ N.omitAt (face s i) j⟩ := by
  simp only [omitAt,face,reindex_comp]
  exact congrArg (fun a : Fin (n+1) → Fin (n+3) =>
    (⟨s ∘ a,N.reindex s a⟩ : Σ t : Fin (n+1) → I, N.obj s ⟶ N.obj t))
    (funext (Fin.succAbove_succAbove_succAbove_predAbove i j))

end Nerve

end SHIGURE.SiteCech
