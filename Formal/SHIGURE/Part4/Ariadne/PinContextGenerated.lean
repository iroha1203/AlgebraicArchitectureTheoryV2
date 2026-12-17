import Formal.SHIGURE.Part4.Ariadne.PinContextStrictTest
import Formal.SHIGURE.Part4.Ariadne.UnifyEquivalence

/-! # Computing Proposition 11.10 with the coordinates of Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)

open Assembly
variable {J : Type*} (C : J → Chart k D (frame L R K c align))
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
  (S : Set D.Candidate) {W : Type*} [Quiver W] (a : Edge W → Edge V) (b : W → V)

/-- The projected relation is unchanged when we eliminate internal
variables using the generated coordinates, at any permission set. -/
theorem generated_image :
    image (Unify.recover C outside cover S ⋙ reading D L R c align S a b) =
      image (reading D L R c align S a b) := by
  have h : Function.Surjective (Unify.recover C outside cover S).obj := by
    intro q
    exact ⟨(Unify.coordinates C outside S).obj q,
      congrArg (fun F => F.obj q) (Unify.coordinates_recover C outside cover S)⟩
  exact h.range_comp (fun q => ((reading D L R c align S a b).obj q).value)

/-- Proposition 11.10. Even an arbitrary external groupoid sees
the same existence test on generated and actual repairs. -/
theorem generated_test {I : Type*} [Groupoid I]
    (g : I ⥤ Expose.Reading (Edge W → A) (W → Vertical (linear k A) (point k A))) :
    Nonempty (StrictPair.Pair
      (Unify.recover C outside cover S ⋙ reading D L R c align S a b) g Set.univ Set.univ) ↔
    Nonempty (StrictPair.Pair (reading D L R c align S a b) g Set.univ Set.univ) := by
  rw [(strictJoin _ g).nonempty_congr, (strictJoin _ g).nonempty_congr, join_iff, join_iff]
  exact iff_of_eq (congrArg (fun z => (z ∩ image g).Nonempty)
    (generated_image D L R c align C outside cover S a b))

end SHIGURE.Ariadne.Pin
