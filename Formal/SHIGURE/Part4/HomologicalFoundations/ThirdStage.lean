import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleForms
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraSection

/-! # Free stages over the original base with fixed coefficients (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Third
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

/-- Use the identity tower to evaluate absolute differentials at a single
augmented algebra. Its two scalar maps coincide definitionally. -/
def single (Q : CommAlgCat.{u} k) (a : Q →ₐ[k] A) : Tower A :=
  ⟨Q, Q, AlgHom.id _ _, a⟩

/-- Maps over A act on both levels by the same homomorphism. -/
def diag {Q R : CommAlgCat.{u} k} {a : Q →ₐ[k] A} {b : R →ₐ[k] A}
    (g : Q →ₐ[k] R) (h : ∀ x, b (g x) = a x) : single Q a ⟶ single R b :=
  ⟨g, g, fun _ => rfl, h⟩

/-- Remember just the upper algebra of a tower, with its augmentation. -/
def top (T : Tower A) := single T.Q T.aug

/-- Forgetting the lower algebra does not change absolute forms. -/
theorem absolute_top (T : Tower A) :
    (Tower.absolute A).obj (top T) = (Tower.absolute A).obj T := rfl

/-- The algebra obtained by applying the free k-algebra functor n times. -/
def layer (T : Tower A) (n : ℕ) :=
  single (stage T.Q n) (T.aug.comp (pull T.Q (empty n)))

/-- Simplicial action in the additional free resolution. -/
def actLayer (T : Tower A) {m n : ℕ} (v : Fin m →o Fin n) : layer T n ⟶ layer T m :=
  diag (pull T.Q v) fun x => congrArg T.aug (DFunLike.congr_fun (pull_empty T.Q v) x)

/-- Evaluate the degree zero stage of this resolution over the given tower. -/
def edge (T : Tower A) : layer T 1 ⟶ top T :=
  diag (pull T.Q (empty 1)) fun _ => rfl

/-- Algebra sections lift to maps over A, even for nonflat coefficients. -/
def sectionEdge (T : Tower A) (s : T.Q →ₐ[k] stage T.Q 1)
    (hs : (evaluate T.Q 0).comp s = AlgHom.id k T.Q) : top T ⟶ layer T 1 :=
  diag s fun x => congrArg T.aug (by
    change pull T.Q (empty 1) (s x) = x
    rw [augmentation_eval]
    exact DFunLike.congr_fun hs x)

/-- The augmented arrow is split before applying any functor. -/
theorem section_edge (T : Tower A) (s : T.Q →ₐ[k] stage T.Q 1)
    (hs : (evaluate T.Q 0).comp s = AlgHom.id k T.Q) :
    sectionEdge T s hs ≫ edge T = 𝟙 (top T) := by
  apply Tower.Hom.ext <;> change (pull T.Q (empty 1)).comp s = AlgHom.id k T.Q <;>
    rw [augmentation_eval, hs]

end SHIGURE.Transitivity.Third
