import Formal.SHIGURE.Part4.Ariadne.FiberTransferData
import Formal.SHIGURE.Part4.Ariadne.FiberClassesAut

/-! # Recovering existence and automorphisms for specified repairs -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}

variable (R : Reading P F δ) (k : B)

/-- A specified repair lifts with its identification exactly when the
marked cone class vanishes. -/
theorem Reading.nonempty_iff (z : C.d 2 3 δ = 0) :
    Nonempty (EndpointFiber P k) ↔ Cone.obstruction F z (R.target.obj k) = 0 :=
  (Equiv.ofBijective _ (R.bijective k)).nonempty_congr.trans
    (Recovery.nonempty_iff F (R.target.obj k) z)

/-- At each actual lift the automorphisms are precisely the classes in
degree minus one of the same cone. -/
def Reading.automorphisms (x : EndpointFiber P k) :
    Aut x ≃* Multiplicative ((Cone.complex F).homology (-1)) := by
  letI := R.equivalence k
  exact ((Functor.FullyFaithful.ofFullyFaithful (R.transfer k)).autMulEquivOfFullyFaithful x).trans
    (autEquiv F (R.target.obj k) ((R.transfer k).obj x))

/-- The representative of an automorphism uses precisely the vertex label
read from its original reidentification in the source. -/
theorem Reading.automorphisms_apply (x : EndpointFiber P k) (g : Aut x) :
    (R.automorphisms k x g).toAdd = project (Cone.complex F) (-1)
      ⟨(R.source.map g.hom.fst).label, (loop_iff F (R.target.obj k)
        ((R.transfer k).obj x) _).mp
          (labels F (R.target.obj k) _ _ ((R.transfer k).map g.hom)).property⟩ :=
  rfl

end SHIGURE.Ariadne.Recovery
