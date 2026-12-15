import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialAction
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialFaces
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Standard simplicial polynomial algebra (Appendices C.1 and C.3)

Implementation notes. Work with all monotone maps at once. The empty
ordinal gives the augmentation, and composition is inverse image of
segments followed by the composition rule for polynomial stages.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory Opposite Simplicial
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
  {m n l : ℕ}

/-- The map associated to any monotone map of finite ordinals. -/
def pull (f : Fin m →o Fin n) : stage A n →ₐ[k] stage A m :=
  act A (cut f) (cut_zero f) n m (cut_top f)

/-- Identity maps retain each layer once. -/
theorem pull_id (n : ℕ) : pull A (OrderHom.id : Fin n →o Fin n) = AlgHom.id _ _ := by
  exact (act_congr A _ (d := OrderHom.id) rfl _ rfl cut_id).trans (act_id A n)

/-- Pullback respects composition, including the empty ordinal. -/
theorem pull_comp (f : Fin m →o Fin n) (g : Fin n →o Fin l) :
    (pull A f).comp (pull A g) = pull A (g.comp f) := by
  unfold pull
  rw [act_comp]
  exact act_congr A _ _ _ _ (fun i _ => congrArg (fun h : ℕ →o ℕ => h i) (cut_comp f g).symm)

/-- The augmented vertex gives the map to the original algebra. -/
def empty (n : ℕ) : Fin 0 →o Fin n :=
  ⟨Fin.elim0, fun i => Fin.elim0 i⟩

/-- All simplicial maps commute with the augmentation. -/
theorem pull_empty (f : Fin m →o Fin n) :
    (pull A (empty m)).comp (pull A f) = pull A (empty n) := by
  rw [pull_comp]
  congr 1
  apply OrderHom.ext
  exact funext fun i => Fin.elim0 i

/-- The simplicial polynomial algebra with degree n given by n+1 free stages. -/
def polynomial : SimplicialObject (CommAlgCat.{u} k) where
  obj i := stage A (i.unop.len + 1)
  map f := CommAlgCat.ofHom (pull A f.unop.toOrderHom)
  map_id _ := CommAlgCat.hom_ext (pull_id A _)
  map_comp f g := CommAlgCat.hom_ext (pull_comp A g.unop.toOrderHom f.unop.toOrderHom).symm

/-- The standard augmented simplicial algebra of C.1. -/
def augmented : SimplicialObject.Augmented (CommAlgCat.{u} k) where
  left := polynomial A
  right := A
  hom :=
    { app := fun i => CommAlgCat.ofHom (pull A (empty (i.unop.len+1)))
      naturality := fun _ _ f => CommAlgCat.hom_ext (pull_empty A f.unop.toOrderHom) }

end SHIGURE.PolynomialResolution
