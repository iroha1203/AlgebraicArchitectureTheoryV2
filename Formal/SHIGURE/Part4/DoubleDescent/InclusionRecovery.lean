import Formal.SHIGURE.Part4.DoubleDescent.InclusionPairs

/-! # Recovery of the original intersections and morphisms in Definition 10.2 -/

noncomputable section
namespace SHIGURE.Inclusion
open CategoryTheory
universe u v w t
variable {C : Type u} [Preorder C] {F : Cᵒᵖ ⥤ Cat.{v,w}} {m : Meets C} {I : Type t}
  {U : I → C}

/-- Extending and reading the overlap maps recovers the original
pairwise data, including the prescribed identifications. -/
theorem Pairs.extend_pairs (A : Pairs F m U) : A.extend.pairs m = A := by
  have h : (A.extend.pairs m).iso = A.iso := by
    funext i j
    exact Iso.ext (pull_self F (A.iso i j).hom)
  cases A
  simp only [Data.pairs, Pairs.extend]
  congr 1

/-- Restricting the maximal overlaps to smaller contexts recovers
every component of the original system. -/
theorem Data.pairs_extend (m : Meets C) (A : Data F U) : (A.pairs m).extend = A := by
  have h : (A.pairs m).extend.iso = A.iso := by
    funext i j V hi hj
    exact Iso.ext (A.restrict i j (m.left _ _) (m.right _ _) (m.inside hi hj))
  cases A
  simp only [Data.pairs, Pairs.extend]
  congr 1

/-- Testing all common subcontexts imposes no extra condition on objects. -/
def pairEquiv (m : Meets C) : Data F U ≃ Pairs F m U where
  toFun := Data.pairs m
  invFun := Pairs.extend
  left_inv := Data.pairs_extend m
  right_inv := Pairs.extend_pairs

/-- Restricting a local map a second time gives its single restriction. -/
theorem pull_map {V X W : C} {A B : Fiber F X} (f : A ⟶ B) (h : V ≤ X) (g : W ≤ V) :
    pull F ((res F h).map f) g = (res F (g.trans h)).map f := by
  have a := Functor.congr_hom (res_comp F h g) f
  simp only [Functor.comp_map] at a
  simp [pull, a]

/-- For arrows the original squares on the binary intersections suffice. -/
def Data.ofSquares (m : Meets C) {A B : Data F U} (f : ∀ i, A.obj i ⟶ B.obj i)
    (sq : ∀ i j, ((A.pairs m).iso i j).hom ≫ (res F (m.left _ _)).map (f i) =
      (res F (m.right _ _)).map (f j) ≫ ((B.pairs m).iso i j).hom) : A ⟶ B where
  app := f
  comm i j _ hi hj := by
    have e := congrArg (fun a => pull F a (m.inside hi hj)) (sq i j)
    simp only [Data.pairs, pull_comp, pull_map, Data.restrict] at e
    exact e

end SHIGURE.Inclusion
