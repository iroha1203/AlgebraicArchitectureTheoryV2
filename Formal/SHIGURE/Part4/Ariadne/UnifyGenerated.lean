import Formal.SHIGURE.Part4.Ariadne.UnifyNatural
import Formal.SHIGURE.Part4.Ariadne.AssemblyCharts

/-! # Generating a single family for all scopes in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Unify
open Assembly Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {J : Type l}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (c : Closed.Covers U)

/-- The same family of charts yields strictly inverse functors for every S.
In particular this applies to a finite closed cover. -/
theorem generated :
    let C := members k lin L H e fin U
    let outside := fun i j h => members_external k lin L H e fin U (i := i) (j := j) h
    ∀ S : Set L.Candidate,
      (coordinates C outside S ⋙ recover C outside c S = 𝟭 _) ∧
      (recover C outside c S ⋙ coordinates C outside S = 𝟭 _) := by
  intro C outside S
  exact ⟨coordinates_recover C outside c S, recover_coordinates C outside c S⟩

end SHIGURE.Ariadne.Unify
