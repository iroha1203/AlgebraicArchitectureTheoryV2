import Formal.SHIGURE.Part5.Transport.LiftReflection
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Fixed

/-! # The lift problem of Chapter 15 as a family of solutions

## Implementation notes

Use the discrete space of visible changes in Δ as the input. A record is a
change in G, with endpoint its image in Q. The marking fixes this endpoint to
the specified visible change. The evaluation retains the change itself and the
allowed values impose membership in Γ. This separates the two tests even when
the restricted map has empty fibers. The composition of different inputs is
addressed separately by the one-object groupoids.
-/

universe u v

noncomputable section

namespace SHIGURE.SolutionFamily.Lifts

open CategoryTheory CategoryTheory.Limits SHIGURE.Transport.Lifting

variable {G : Type u} {Q : Type v} [Group G] [Group Q]
  (r : G →* Q) (Γ : Subgroup G) (Δ : Subgroup Q)

/-- The endpoint of a record is the visible change it induces. -/
def endpoint : Discrete G ⥤ Discrete Q :=
  Discrete.functor fun g => Discrete.mk (r g)

/-- The input retains the visible compatibility condition. -/
def input : Discrete Δ ⥤ Discrete Q :=
  Discrete.functor fun δ => Discrete.mk δ.val

/-- At every input the admissible values are precisely the elements of Γ. -/
def admissible : Subfunctor ((Functor.const (Discrete Δ)).obj G) where
  obj _ := (Γ : Set G)
  map _ := Set.Subset.rfl

/-- Construction 20.5 applied to the primitive endpoint and subgroup tests.
The record functor is fixed and the evaluation ignores no part of the change. -/
def evaluation : Evaluation (fixed (endpoint r) (input Δ)) :=
  fixedEvaluation (endpoint r) (input Δ) ((Functor.const (Discrete Δ)).obj G) (admissible Γ Δ)
    (fun _ c _ => c.as) (fun _ {_ _} γ _ _ _ => Discrete.eq_of_hom γ) (fun _ _ _ => rfl)

variable {Δ} (δ : Δ)

/-- The actual objects of the solution family at δ, before forgetting either
the endpoint identification or the allowed value. -/
abbrev Solution := (evaluation r Γ Δ).family.obj ⟨Discrete.mk δ⟩

/-- The endpoint mark and the value test give the two conditions of Theorem 15.8. -/
def readLift (x : Solution r Γ δ) : Fiber r Γ δ :=
  ⟨⟨x.fst.fst.as, by
    have h : x.fst.fst.as = x.snd.as.val := (evaluation r Γ Δ).value_eq x
    rw [h]
    exact x.snd.as.property⟩, Discrete.eq_of_hom x.fst.iso.hom⟩

/-- The mark and the allowed value induced by a compatible lift. -/
def realize (γ : Fiber r Γ δ) : Solution r Γ δ :=
  (evaluation r Γ Δ).atInputObj (Discrete.mk δ) (Discrete.mk γ.val.val)
    (Discrete.eqToIso γ.property) γ.val rfl

/-- A mark in a discrete category is determined by its endpoints. -/
private theorem discrete_ext {C D I : Type*} [Category C] [Category D]
    {F : C ⥤ Discrete I} {H : D ⥤ Discrete I} {x y : CategoricalPullback F H}
    (hx : x.fst = y.fst) (hy : x.snd = y.snd) : x = y := by
  rcases x with ⟨c, d, α⟩
  rcases y with ⟨c', d', β⟩
  change c = c' at hx
  change d = d' at hy
  subst c' d'
  have h : α = β := Iso.ext (Subsingleton.elim _ _)
  cases h
  rfl

/-- Every compatible lift is realized by exactly one solution. The inverse
uses uniqueness of the discrete marks, including the value identification. -/
def lifts : Solution r Γ δ ≃ Fiber r Γ δ where
  toFun := readLift r Γ δ
  invFun := realize r Γ δ
  left_inv x := by
    have hm : (realize r Γ δ (readLift r Γ δ x)).fst = x.fst :=
      discrete_ext (I := Q) rfl (Subsingleton.elim (α := Discrete PUnit.{1}) _ _)
    exact discrete_ext (I := G) hm
      (Discrete.ext ((evaluation r Γ Δ).value_unique _ _ hm))
  right_inv _ := rfl

/-- The projection of Construction 20.5 has precisely the lift objects of
Theorem 15.8 in its strict fiber. -/
def strictLifts :
    (evaluation r Γ Δ).projection.Fiber (Discrete.mk δ) ≃ Fiber r Γ δ :=
  (verticalObjects (evaluation r Γ Δ).family (Discrete.mk δ)).symm.trans (lifts r Γ δ)

/-- There is a solution exactly on the image of the compatible subgroup.
No surjectivity or preselected lift is needed. -/
theorem nonempty_iff : Nonempty (Solution r Γ δ) ↔ (δ : Q) ∈ Γ.map r :=
  (lifts r Γ δ).nonempty_congr.trans (nonempty_fiber_iff_mem_map r Γ δ)

end SHIGURE.SolutionFamily.Lifts
