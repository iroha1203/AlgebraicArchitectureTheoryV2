import Formal.SHIGURE.Part4.Ariadne.FiberSquareData

/-! # Transporting each chosen isomorphism without quotienting -/

noncomputable section
namespace SHIGURE.Ariadne.Endpoint
open CategoryTheory Limits ConstrainedChanges

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : A ⥤ B} {Q : C ⥤ D} (U : A ⥤ C) (V : B ⥤ D)
  (e : U ⋙ Q ≅ P ⋙ V) (k : B)

variable [V.Full] [V.Faithful]

/-- Reversing the square and lifting the isomorphism along the target
functor recovers the exact identification. -/
def identifications (a : A) : (P.obj a ≅ k) ≃ (Q.obj (U.obj a) ≅ V.obj k) :=
  (Functor.FullyFaithful.ofFullyFaithful V).isoEquiv.trans {
    toFun := fun i => e.app a ≪≫ i
    invFun := fun j => (e.app a).symm ≪≫ j
    left_inv := by intro i; simp
    right_inv := by intro i; simp }

/-- The source object and its identification are transported bijectively. -/
def objects (b : Function.Bijective U.obj) :
    EndpointFiber P k ≃ EndpointFiber Q (V.obj k) :=
  (coordinates P k).trans
    ((Equiv.sigmaCongr (Equiv.ofBijective U.obj b) (identifications U V e k)).trans
      (coordinates Q (V.obj k)).symm)

/-- The bijection is precisely the object map of the comparison. -/
theorem object_bijective (b : Function.Bijective U.obj) :
    Function.Bijective (transport U V e k).obj :=
  (objects U V e k b).bijective

end SHIGURE.Ariadne.Endpoint
