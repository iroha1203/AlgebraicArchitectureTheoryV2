import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveData

/-! # Transport of the context equations in Definition 10.4

## Implementation notes

The overlap square restricts to any smaller context, even for a
noninvertible family of maps. We use invertibility only to cancel the
map on the initial patch of a path. This lets us compare the two paths
on the given triple intersection before constructing descent data for
the target, whose cocycle is precisely what remains to be proved.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory
universe u v w t
variable {C : Type u} [Preorder C] {F : Cᵒᵖ ⥤ Cat.{v,w}} {m : Meets C}
  {I : Type t} {U : I → C} {A B : Raw F m U}

/-- The component of a transition morphism on an ordered pair gives
the structure-preserving square of Definition 10.2. -/
theorem edge_naturality (f : A ⟶ B) (i j : I) :
    (res F (m.right (U i) (U j))).map (f.app j) ≫ (edge B i j).hom =
      (edge A i j).hom ≫ (res F (m.left (U i) (U j))).map (f.app i) :=
  congrFun f.comm (i, j)

/-- The comparison maps in Definition 10.4 identify the sides of
the restricted square with the single restrictions of the chart maps. -/
theorem pull_edge_naturality (f : A ⟶ B) (i j : I) {V : C}
    (g : V ≤ m.inter (U i) (U j)) :
    (res F (g.trans (m.right _ _))).map (f.app j) ≫ pull F (edge B i j).hom g =
      pull F (edge A i j).hom g ≫ (res F (g.trans (m.left _ _))).map (f.app i) := by
  have sq := congrArg (fun a => pull F a g) (edge_naturality f i j)
  simp only [pull_comp, pull_map] at sq
  exact sq

/-- For Theorem 10.6 the context unit and cocycle equations pass
along any isomorphism of the underlying transitions. -/
theorem transport (e : A ≅ B) (h : valid F m U A) : valid F m U B := by
  have iso (i : I) : IsIso (e.hom.app i) :=
    (Transition.forget (source F m U) (target F m U) ⋙
      Pi.eval (fun k => Fiber F (U k)) i).map_isIso e.hom
  refine ⟨?_, ?_⟩
  · intro i
    haveI := iso i
    apply (cancel_epi ((res F (m.right (U i) (U i))).map (e.hom.app i))).mp
    rw [edge_naturality e.hom i i, h.1 i, Category.id_comp, Category.comp_id]
  · intro i j l
    dsimp only
    let a := m.left (m.inter (U i) (U j)) (U l)
    let b := m.right (m.inter (U i) (U j)) (U l)
    haveI := iso l
    apply (cancel_epi ((res F b).map (e.hom.app l))).mp
    rw [← Category.assoc,
      pull_edge_naturality e.hom j l (m.inside (a.trans (m.right _ _)) b),
      Category.assoc, pull_edge_naturality e.hom i j a, ← Category.assoc, h.2 i j l,
      pull_edge_naturality e.hom i l (m.inside (a.trans (m.left _ _)) b)]

end SHIGURE.Inclusion.Nerve
