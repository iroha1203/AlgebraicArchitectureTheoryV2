import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsContext

/-! # The two equations on inclusion covers in Definitions 10.2 and 10.4

## Implementation notes

The diagonal evaluation uses the given self-intersection. For the
triple test choose the same bracketing as in the original context
nerve. The middle vertex is shared by the two adjacent edges.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory
universe u v w t
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) (m : Meets C)
  {I : Type t} (U : I → C)

/-- The family of triple intersections with the chosen bracketing. -/
def triples (a : I × I × I) := m.inter (m.inter (U a.1) (U a.2.1)) (U a.2.2)

/-- The original diagonal and triple tests, packaged as four restrictions. -/
def equations : Transition.Tests (source F m U) (target F m U)
    (Charts F (fun i => m.inter (U i) (U i))) (Charts F (triples m U)) :=
  let R := Pi.comap (fun x : I × I => Fiber F (m.inter (U x.1) (U x.2))) (fun i => (i, i))
  let i := fun a : I × I × I => a.1
  let j := fun a : I × I × I => a.2.1
  let k := fun a : I × I × I => a.2.2
  let h := fun a => m.left (m.inter (U (i a)) (U (j a))) (U (k a))
  let g := fun a => m.right (m.inter (U (i a)) (U (j a))) (U (k a))
  ⟨source F m U ⋙ R, ⟨R, ⟨Iso.refl _, Iso.refl _⟩⟩,
    vertices F U (triples m U) k g,
    vertices F U (triples m U) j (fun a => (h a).trans (m.right _ _)),
    vertices F U (triples m U) i (fun a => (h a).trans (m.left _ _)),
    testEdge F m U (triples m U) j k (fun a => m.inside ((h a).trans (m.right _ _)) (g a)),
    testEdge F m U (triples m U) i j h,
    testEdge F m U (triples m U) i k (fun a => m.inside ((h a).trans (m.left _ _)) (g a))⟩

/-- The edge presentation checks exactly the unit and triple conditions
used in the context comparison of Theorem 10.3. -/
theorem equations_iff (X : Raw F m U) :
    (equations F m U).valid X ↔ valid F m U X := by
  apply and_congr
  · change (𝟙 _ ≫ _ ≫ 𝟙 _ = 𝟙 _) ↔ _
    rw [Category.id_comp, Category.comp_id]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  · constructor
    · intro h i j k
      have w := congrFun h (i, j, k)
      dsimp only [equations, Pi.comp_apply] at w
      rw [testEdge_pull, testEdge_pull, testEdge_pull] at w
      exact w
    · intro h
      funext ⟨i,j,k⟩
      dsimp only [equations, Pi.comp_apply]
      rw [testEdge_pull, testEdge_pull, testEdge_pull]
      exact h i j k

end SHIGURE.Inclusion.Nerve
