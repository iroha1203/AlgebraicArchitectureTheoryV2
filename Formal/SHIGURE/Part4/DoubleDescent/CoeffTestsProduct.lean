import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsData
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveData

/-! # Componentwise unit and cocycle tests in Theorem 10.6

## Implementation notes

When contexts vary, the overlap and test categories can vary with them.
Dependent products retain the endpoint comparisons of Definition 10.4.
Taking just the conjunction of the predicates would lose the edges
needed to compare tests across a change of direction.
-/

noncomputable section
namespace SHIGURE.Transition.Family
open CategoryTheory
universe t u v a b w c d e l
variable {I : Type t} {C : I → Type u} {D : I → Type a}
  [∀ i, Category.{v} (C i)] [∀ i, Category.{b} (D i)]
  (p q : ∀ i, C i ⥤ D i)
  {T : I → Type d} [∀ i, Category.{e} (T i)]

/-- Assemble the two endpoint identifications of each edge in Definition 10.4. -/
def productEdge {x y : ∀ i, C i ⥤ T i} (E : ∀ i, Edge (p i) (q i) (x i) (y i)) :
    Edge (Functor.pi p) (Functor.pi q) (Functor.pi x) (Functor.pi y) where
  restrict := Functor.pi fun i => (E i).restrict
  comparison := ⟨NatIso.pi (F := fun i => 𝟭 (C i) ⋙ x i)
      (G := fun i => p i ⋙ (E i).restrict) (fun i => (E i).comparison.src),
    NatIso.pi (F := fun i => 𝟭 (C i) ⋙ y i)
      (G := fun i => q i ⋙ (E i).restrict) (fun i => (E i).comparison.tgt)⟩

variable {U : I → Type w} [∀ i, Category.{c} (U i)]
  (L : ∀ i, Tests (p i) (q i) (U i) (T i))

/-- The simultaneous tests of Theorem 10.6 use the same middle vertex
for the two successive edges at every index. -/
def productTests : Tests (Functor.pi p) (Functor.pi q) (∀ i, U i) (∀ i, T i) where
  vertex := Functor.pi fun i => (L i).vertex
  diag := productEdge p q fun i => (L i).diag
  start := Functor.pi fun i => (L i).start
  middle := Functor.pi fun i => (L i).middle
  last := Functor.pi fun i => (L i).last
  first := productEdge p q fun i => (L i).first
  second := productEdge p q fun i => (L i).second
  outer := productEdge p q fun i => (L i).outer

/-- Componentwise detection in Theorem 10.6 applies to any simultaneous
transition, before imposing either of the two equations. -/
theorem productTests_iff (X : Raw p q) :
    (productTests p q L).valid X ↔ ∀ i, (L i).valid ((atIndex p q i).obj X) := by
  constructor
  · exact fun h i => ⟨congrFun h.1 i, congrFun h.2 i⟩
  · exact fun h => ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

end SHIGURE.Transition.Family
