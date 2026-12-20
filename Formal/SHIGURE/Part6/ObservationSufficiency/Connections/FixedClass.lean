import Formal.SHIGURE.Part5.Transport.SectionOrder
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Stabilizer
import Mathlib.CategoryTheory.SingleObj

/-! # A single isomorphism class does not guarantee a section

Section 20.5. We use the actual surjection of Chapter 15 from four to
two elements as a functor between one-object groupoids. Every mark in the
fiber is isomorphic to every other mark, even after an arbitrary change
of the input identification. Nevertheless even a section up to a natural
isomorphism would split the original group extension.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Sections

open CategoryTheory ConstrainedChanges Transport.Lifting

variable {G Q : Type*} [Group G] [CommGroup Q] (r : G →* Q)

/-- A marked section of a one-object groupoid gives a genuine group
section when the target is commutative. -/
theorem single_splits (s : Over r.toFunctor (𝟭 _)) :
    Function.RightInverse ((SingleObj.mapHom Q G).symm s.fst) r := by
  intro x
  let a := SingleObj.star Q
  let τ : a ⟶ a := x
  have hn := s.iso.hom.naturality τ
  let t : Q := s.iso.hom.app a
  change t * r (s.fst.map τ) = x * t at hn
  rw [mul_comm x] at hn
  exact mul_left_cancel hn

/-- Every arrow into the unique object has a lift, so all objects in
the marked fiber are isomorphic, regardless of their identification. -/
theorem single_connected (surj : Function.Surjective r) (a : SingleObj Q)
    (x y : EndpointFiber r.toFunctor a) : Nonempty (x ≅ y) := by
  obtain ⟨g, hg⟩ := surj ((x.iso ≪≫ y.iso.symm).hom)
  let f : x.fst ⟶ y.fst := g
  have h : r.toFunctor.map f ≫ y.iso.hom = x.iso.hom := by
    change r.toFunctor.map f = (x.iso ≪≫ y.iso.symm).hom at hg
    rw [hg]
    simp
  exact ⟨asIso (endpointFiberHom _ _ f h : x ⟶ y)⟩

/-- The actual fiber is nonempty. Each possible reidentification of
the input determines the same isomorphism class as the identity. -/
theorem four_fixed (a : SingleObj (Multiplicative (ZMod 2))) :
    ∃ x : EndpointFiber Four.reduce.toFunctor a, ∀ g : Aut a,
      Nonempty (x ≅ endpointFiberObj Four.reduce.toFunctor a x.fst (x.iso ≪≫ g)) := by
  let x := endpointFiberObj Four.reduce.toFunctor a (SingleObj.star _) (Iso.refl _)
  exact ⟨x, fun _ => single_connected Four.reduce Four.onto a _ _⟩

/-- Section 20.5. The fixed class in this fiber does not lift to a
coherent choice on the base groupoid. -/
theorem four_no_section : ¬ Nonempty (Over Four.reduce.toFunctor (𝟭 _)) := by
  rintro ⟨s⟩
  apply Four.no_splitting
  exact ⟨{ toMonoidHom := (SingleObj.mapHom _ _).symm s.fst
           rightInverse_rightHom := single_splits Four.reduce s }⟩

end SHIGURE.SolutionFamily.Sections
