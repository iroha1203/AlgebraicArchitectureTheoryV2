import Formal.SHIGURE.Part4.Ariadne.FiberTransferData
import Formal.SHIGURE.Part4.Ariadne.FiberClassesQuotient

/-! # Isomorphism classes of the specified fiber in Theorem 11.21

The coordinate functor descends directly to the quotient so that the
class of a repair retains its specified comparison to the target.
Choosing a representative of each class would obscure this computation.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}
  (R : Reading P F δ) (k : B)

/-- Transport the classes used in Theorem 11.21. The comparison square
lifts isomorphisms between images and supplies a preimage of every object. -/
def Reading.classes :
    Quotient (isIsomorphicSetoid (EndpointFiber P k)) ≃ Classes F (R.target.obj k) := by
  let f : Quotient (isIsomorphicSetoid (EndpointFiber P k)) → Classes F (R.target.obj k) :=
    Quotient.lift (fun x => component F (R.target.obj k) ((R.transfer k).obj x))
      (fun _ _ ⟨i⟩ => Quotient.sound ⟨(R.transfer k).mapIso i⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · letI := R.equivalence k
    let ff := Functor.FullyFaithful.ofFullyFaithful (R.transfer k)
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    change Quotient.mk (isIsomorphicSetoid (Fiber F (R.target.obj k))) ((R.transfer k).obj x) =
      Quotient.mk _ ((R.transfer k).obj y) at h
    obtain ⟨i⟩ := Quotient.exact h
    exact Quotient.sound ⟨ff.preimageIso i⟩
  · intro b
    refine Quotient.inductionOn b ?_
    intro y
    obtain ⟨x, h⟩ := (R.bijective k).surjective y
    exact ⟨Quotient.mk _ x, congrArg (component F (R.target.obj k)) h⟩

/-- Compute `Reading.classes` on a representative using the same fiber
functor that transports its reidentification with the target. -/
theorem Reading.classes_apply (x : EndpointFiber P k) :
    R.classes k (Quotient.mk _ x) = component F (R.target.obj k) ((R.transfer k).obj x) :=
  rfl

end SHIGURE.Ariadne.Recovery
